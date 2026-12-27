"""Prints a Markdown summary of a Bazel profile: how long the build took, and what took the time.

    bazel test --noslim_profile --profile=/tmp/profile.gz //...
    python3 bazel/profile_summary.py /tmp/profile.gz

Without --noslim_profile, Bazel may merge the short events that this counts. A step that Bazel does by
itself, such as writing a small file, is not counted. A step's time is that of its process, so the time
it waited for a free processor is left out.
"""

import bisect
import collections
import gzip
import json
import sys

SLOWEST = 10


def duration(microseconds):
    seconds = microseconds / 1e6
    if seconds < 59.95:
        return f"{seconds:.1f} s"
    minutes, seconds = divmod(round(seconds), 60)
    return f"{minutes} min {seconds} s"


def analyze(events):
    """The elapsed time, the critical path as {step: time}, {step: time} of what ran, and the number cached."""
    events = [e for e in events if e.get("ph") == "X"]
    elapsed = max(e["ts"] + e["dur"] for e in events) - min(e["ts"] for e in events)
    # Bazel names these "action 'Compiling Lean module X'".
    path = {
        e["name"].removeprefix("action '").removesuffix("'"): e["dur"]
        for e in events
        if e.get("cat") == "critical path component"
    }

    # What happens inside a step is recorded on the step's thread, during the step.
    steps = collections.defaultdict(list)
    for e in events:
        if e.get("cat") == "action processing":
            steps[e["tid"]].append((e["ts"], e["ts"] + e["dur"], e["name"]))
    for thread in steps.values():
        thread.sort()

    def step_of(event):
        thread = steps.get(event["tid"], [])
        i = bisect.bisect_right(thread, event["ts"], key=lambda step: step[0]) - 1
        if i >= 0 and event["ts"] <= thread[i][1]:
            return event["tid"], i
        return None

    ran, looked_up = collections.Counter(), set()
    for e in events:
        if e["name"] == "subprocess.run":
            ran[step_of(e)] += e["dur"]
        elif e.get("cat") == "remote action cache check":
            looked_up.add(step_of(e))
    for found in (ran, looked_up):
        if None in found:
            raise ValueError("the profile has a process or a cache lookup outside any step")
    times = [(steps[tid][i][2], time) for (tid, i), time in ran.items()]
    return elapsed, path, times, len(looked_up - set(ran)), bool(looked_up)


def summary(events):
    elapsed, path, times, cached, cache_read = analyze(events)
    total = len(times) + cached
    if cache_read:
        cache = f"{cached} of {total} steps ({cached / total:.0%})"
    else:
        cache = "not read in this run"
    lines = [
        "## Bazel build performance",
        "",
        "| | |",
        "| --- | --- |",
        f"| Total time | {duration(elapsed)} |",
        f"| Critical path | {duration(sum(path.values()))} |",
        f"| Steps run | {len(times)} |",
        f"| Steps taken from the cache | {cache} |",
        "",
        "The critical path is the longest chain of steps that wait for each other. More processors cannot"
        " make the build faster than that.",
    ]
    if times:
        lines += ["", "| Slowest steps | Time | On the critical path |", "| --- | ---: | --- |"]
        for name, time in sorted(times, key=lambda step: -step[1])[:SLOWEST]:
            lines.append(f"| {name} | {duration(time)} | {'yes' if name in path else ''} |")
    return "\n".join(lines)


def main(path):
    with gzip.open(path, "rt", encoding="utf-8") as file:
        print(summary(json.load(file)["traceEvents"]))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
