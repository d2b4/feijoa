"""The rule by which tests judge how a count grows with the size of the input (docs/testing.md, "Allocation ladders").

tests/boundaries.sh applies it to the allocations of the checker and the extractor, and tests/steps.py to the
steps of extracted programs."""
import math

RISE = 0.5

def ladder_failure(name, counts, p):
    """Why the counts at N, 2N, 4N break the case's bound 1.25 * 2^p or rise in exponent, or None."""
    (n, a1), (_, a2), (_, a4) = counts
    bound = 1.25 * 2 ** p
    for lo, hi, x, y in ((f"N={n}", "2N", a1, a2), ("2N", "4N", a2, a4)):
        if y > bound * x:
            return f"{name}: ratio {y / x:.2f} from {lo} to {hi} exceeds the bound {bound} ({x} -> {y})"
    rise = math.log2(a4 / a2) - math.log2(a2 / a1)
    if rise > RISE:
        return (f"{name}: rising exponent, log2 of the ratio grew by {rise:.2f} > {RISE} "
                f"({a2 / a1:.2f} then {a4 / a2:.2f}; {a1} -> {a2} -> {a4})")
    return None
