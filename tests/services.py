#!/usr/bin/env python3
"""Compare the two services of examples/services with models in Python, on bytes.

Usage: python3 tests/services.py DIRECTORY

DIRECTORY has the native programs `jobs_tree` and `limits_tree`, made from the entries of these names in
examples/services/Runs.fj. The formats and the models here are written without looking at the Feijoa ones.
tests/extraction.sh runs this, and it takes about two seconds.
"""
import collections
import json
import random
import subprocess
import sys

R = random.Random(715)
OK, NO, BAD = [1, 0], [1, 1, 0], [1, 1, 1]


def number(n):
    out = []
    while n > 127:
        out.append(128 + n % 128)
        n //= 128
    return out + [n]


def read_number(m, i):
    """The number at `i` and the place after it, or None. It has at most 9 digits, and the last of several is not 0."""
    n = shift = 0
    start = i
    while i < len(m):
        n += (m[i] & 127) << shift
        shift += 7
        i += 1
        if m[i - 1] < 128:
            return None if m[i - 1] == 0 and i - start > 1 else (n, i)
        if i - start == 9:
            return None
    return None


def text(b):
    return number(len(b)) + list(b)


def read_text(m, i):
    n = read_number(m, i)
    if n is None or n[1] + n[0] > len(m):
        return None
    return m[n[1]:n[1] + n[0]], n[1] + n[0]


def frames(data):
    """The complete messages. What is left at the end is unfinished."""
    i = 0
    while i + 2 <= len(data) and i + 2 + 256 * data[i] + data[i + 1] <= len(data):
        end = i + 2 + 256 * data[i] + data[i + 1]
        yield data[i + 2:end]
        i = end


def job_request(m):
    if m[:1] == [0]:
        n = read_number(m, 1)
        b = n and read_text(m, n[1])
        return ("put", n[0], b[0]) if b and b[1] == len(m) else None
    if m == [1, 0]:
        return ("take",)
    for tag, kind in ([1, 1, 0], "finish"), ([1, 1, 1, 0], "release"), ([1, 1, 1, 1], "peek"):
        if m[:len(tag)] == tag:
            n = read_number(m, len(tag))
            return (kind, n[0]) if n and n[1] == len(m) else None
    return None


def job_queue(data):
    waiting, running, out = collections.OrderedDict(), {}, []
    for m in frames(data):
        r = job_request(m)
        if r is None:
            reply = BAD
        elif r[0] == "put":
            reply = NO if r[1] in waiting or r[1] in running else OK
            if reply is OK:
                waiting[r[1]] = r[2]
        elif r[0] == "take":
            reply = NO
            if waiting:
                n, b = waiting.popitem(last=False)
                running[n] = b
                reply = [0] + number(n) + text(b)
        elif r[0] == "peek":
            b = waiting.get(r[1], running.get(r[1]))
            reply = NO if b is None else [0] + number(r[1]) + text(b)
        else:
            reply = OK if r[1] in running else NO
            if reply is OK:
                b = running.pop(r[1])
                if r[0] == "release":
                    waiting[r[1]] = b
        out += reply
    return out


def limiter(limit, window, data):
    clock, allowed, out = 0, [], []
    for m in frames(data):
        c = read_number(m, 0)
        t = c and read_number(m, c[1])
        if not t or t[1] != len(m):
            out += [1, 1]
            continue
        clock = max(clock, t[0])
        recent = sum(1 for d, u in allowed if d == c[0] and clock < u + window)
        out += [0] if recent < limit else [1, 0]
        if recent < limit:
            allowed.append((c[0], clock))
    return out


def job_message(names):
    kind, n = R.choice(["put", "put", "put", "take", "take", "finish", "release", "peek"]), number(R.randrange(names))
    if kind == "put":
        return [0] + n + text([R.randrange(256) for _ in range(R.choice([0, 1, 5, 200]))])
    return {"take": [1, 0], "finish": [1, 1, 0] + n, "release": [1, 1, 1, 0] + n, "peek": [1, 1, 1, 1] + n}[kind]


def spoil(m):
    """Mostly the message, and sometimes one that is cut, longer, or changed in one byte."""
    if R.random() < 0.8:
        return m
    i = R.randrange(len(m) + 1)
    return R.choice([m[:i], m + [R.randrange(256)], m[:i] + [R.randrange(256)] + m[i + 1:], m[:-1] + [m[-1] | 128, 0]])


def stream(messages):
    data = [b for m in messages for b in [len(m) // 256, len(m) % 256] + m]
    return data[:len(data) - R.choice([0, 0, 1, 3])]


def compare(name, args, expected, limit=30):
    p = subprocess.run([f"{sys.argv[1]}/{name}"], input=json.dumps(args), capture_output=True, text=True, timeout=limit)
    if p.returncode != 0 or json.loads(p.stdout) != expected:
        sys.exit(f"ERROR: native {name} on {str(args)[:300]} gave exit {p.returncode}, {p.stdout[:200]} {p.stderr[:200]}, not {str(expected)[:200]}")


for size in [0, 1, 5] + [60] * 12 + [3000]:
    data = stream([spoil(job_message(R.choice([3, 40, 10 ** 9, 2 ** 65]))) for _ in range(size)])
    compare("jobs_tree", [data], job_queue(data))
    clock, messages = 0, []
    for _ in range(size):
        clock += R.choice([0, 0, 1, 1, 7])
        messages.append(spoil(number(R.randrange(4)) + number(max(0, clock - R.choice([0, 0, 0, 5])) + R.choice([0] * 200 + [2 ** 63 - 1000, 2 ** 63]))))
    data, limit, window = stream(messages), R.choice([0, 1, 3, 50]), R.choice([0, 1, 10, 400])
    compare("limits_tree", [limit, window, data], limiter(limit, window, data))

# Messages with one very long number each. They are refused after a few digits. Reading them to the end takes about
# half a second for each, and misses the limit of 8 seconds (#716). Both runs together take about half a second.
long = [255] * 65000 + [1]
data = stream([[0] + long] * 20)
compare("jobs_tree", [data], job_queue(data), 8)
data = stream([[0, 1] + long, long + [1]] * 10)
compare("limits_tree", [3, 10, data], limiter(3, 10, data), 8)

# Names that share a hash in `Programs.HashMap`, where they are all in one list. A client can choose them. Over that
# map both runs miss the limit, and over the tree each takes about half a second. Each client asks once, so the
# rate limiter allows everything.
names = [number(k * 1048573) for k in range(40000)]
data = [b for m in [[0] + n + [0] for n in names[:20000]] + [m for n in names[:20000] for m in ([1, 0], [1, 1, 0] + n)]
        for b in [0, len(m)] + m]
compare("jobs_tree", [data], job_queue(data), 8)
data = [b for k, n in enumerate(names) for m in [n + number(k)] for b in [0, len(m)] + m]
compare("limits_tree", [3, 10, data], [0] * len(names), 8)
print("     two services agree with their models on", 32, "streams of bytes, and long numbers or chosen names don't slow them down")
