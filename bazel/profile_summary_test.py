"""Tests of profile_summary.py. Run: python3 bazel/profile_summary_test.py"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import profile_summary

S = 1_000_000


def event(cat, name, start, seconds, tid=1):
    return {"cat": cat, "name": name, "ph": "X", "ts": start * S, "dur": seconds * S, "pid": 1, "tid": tid}


def step(name, start, seconds, tid=1):
    return event("action processing", name, start, seconds, tid)


def run(start, seconds, tid=1):
    return event("general information", "subprocess.run", start, seconds, tid)


def lookup(start, tid=1):
    return event("remote action cache check", "check cache hit", start, 0, tid)


class ProfileSummaryTest(unittest.TestCase):
    def test_each_number(self):
        text = profile_summary.summary(
            [
                {"name": "thread_name", "ph": "M", "pid": 1, "tid": 1, "args": {"name": "x"}},
                event("build phase marker", "Launch Blaze", 0, 1),
                step("Compiling Lean module A", 1, 80),
                lookup(1),
                run(11, 70),  # after 10 s of waiting for a processor
                step("Compiling Lean module B", 1, 2, tid=2),
                lookup(1, tid=2),
                step("Checking C", 3, 5, tid=2),
                lookup(3, tid=2),
                run(3, 5, tid=2),
                step("Compiling Lean module D", 8, 1, tid=2),
                lookup(8, tid=2),
                step("Writing file E", 9, 1, tid=2),
                event("critical path component", "action 'Compiling Lean module A'", 1, 80, tid=0),
                event("critical path component", "action 'Compiling Lean module D'", 8, 1, tid=0),
            ]
        )
        self.assertIn("| Total time | 1 min 21 s |", text)
        self.assertIn("| Critical path | 1 min 21 s |", text)
        self.assertIn("| Steps run | 2 |", text)
        self.assertIn("| Steps taken from the cache | 2 of 4 steps (50%) |", text)
        self.assertTrue(
            text.endswith("| Compiling Lean module A | 1 min 10 s | yes |\n| Checking C | 5.0 s |  |"), text
        )

    def test_a_run_that_does_not_read_the_cache_has_no_hit_rate(self):
        text = profile_summary.summary([step("Checking A", 0, 5), run(0, 5)])
        self.assertIn("| Steps taken from the cache | not read in this run |", text)

    def test_only_the_slowest_are_listed(self):
        events = []
        for i in range(20):
            events += [step(f"Checking M{i:02}", 100 * i, i + 1), run(100 * i, i + 1)]
        text = profile_summary.summary(events)
        self.assertIn("Checking M10 |", text)
        self.assertNotIn("Checking M09 |", text)

    def test_a_process_outside_any_step_is_an_error(self):
        with self.assertRaises(ValueError):
            profile_summary.summary([step("Checking A", 0, 5), run(7, 1)])


if __name__ == "__main__":
    unittest.main()
