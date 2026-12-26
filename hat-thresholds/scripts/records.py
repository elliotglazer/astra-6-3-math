"""Reconstruction of the six-seat record test in the matching review.

Tags are integer bitmasks. Zero is a retained blank. A negative entry is a
placeholder. Label permutations need not be enumerated. A fresh pair can
introduce two names at once, in which case its order is immaterial.
"""
from functools import lru_cache

HOLE = -1


def lists(n, m=0):
    if not n:
        yield ()
        return
    for tail in lists(n-1, m):
        yield (0,) + tail
    for i in range(m+1):
        more = max(m, i+1)
        for tail in lists(n-1, more):
            yield (1 << i,) + tail
        for j in range(i+1, more+1):
            for tail in lists(n-1, max(more, j+1)):
                yield ((1 << i) | (1 << j),) + tail


def scan(tags):
    seen = repeated = covered = matched = 0
    for i, x in enumerate(tags):
        if x <= 0:
            continue
        repeated |= seen & x
        seen |= x
        if x.bit_count() == 2 and not (x & covered):
            matched |= 1 << i
            covered |= x
    return matched, covered, seen, seen ^ repeated


def blank(tags, i, value):
    return tags[:i] + (value,) + tags[i+1:]


def erase(tags, matched, private):
    return tuple(HOLE if x > 0 and x & private and not (matched >> i & 1)
                 else x for i, x in enumerate(tags))


@lru_cache(100000)
def record_stats(rec):
    matched, covered, _, private = scan(rec)
    tests = set()
    u = 0
    for i, x in enumerate(rec):
        if matched >> i & 1:
            c = (x & private).bit_count()
            u += c != 2
            if c == 1:
                tests.add(i)
    return frozenset(tests), u, matched, covered


@lru_cache(100000)
def predict(rec, i):
    tmp = blank(rec, i, HOLE)
    matched, _, _, private = scan(tmp)
    return erase(tmp, matched, private)


@lru_cache(100000)
def direct(tags):
    matched, covered, seen, private = scan(tags)
    rec = erase(tags, matched, private)
    t, u, m, c = record_stats(rec)
    assert (m, c) == (matched, covered)
    b0 = sum(1 for i, x in enumerate(tags)
             if matched >> i & 1 and not (x & private))
    return rec, private, matched, covered, b0, t, u, matched.bit_count() - 2*seen.bit_count()


def main():
    if not __debug__:
        raise SystemExit("Use unoptimized Python for the assertions.")
    count = deletions = upper = lower = tested = most = free = 0
    for tags in lists(6):
        count += 1
        rec, private, matched, covered, b0, t, u, level = direct(tags)
        keys = set()
        for v in t:
            test = predict(rec, v)
            erased = [i for i in range(6) if rec[i] != test[i]]
            assert len(erased) <= 2 and min(i for i in erased if matched >> i & 1) == v
            assert abs(len(record_stats(test)[0])-len(t)) <= 10
            assert test not in keys
            keys.add(test)
            tested += 1
            most = max(most, len(erased))
        for i, x in enumerate(tags):
            deletions += 1
            view, _, m, c, z, new_t, new_u, seen_level = direct(blank(tags, i, 0))
            view = blank(view, i, HOLE)
            shift = seen_level - level
            assert (covered ^ c).bit_count() <= 2 and abs(z-b0) <= 8
            own = (x & private).bit_count()
            if not (matched >> i & 1):
                assert m == matched and own <= 1
                if own:
                    assert shift == 2 and view == rec and new_u == u
                else:
                    assert shift == 0 and predict(rec, i) == view
                    assert abs(len(t) - len(new_t)) <= 6 and abs(u-new_u) <= 6
                    free += 1
            elif own == 1:
                if shift == 2:
                    assert u == new_u
                    upper += 1
                else:
                    assert shift == 1 and abs(u-new_u) <= 10
                    assert i in t and predict(rec, i) == view
                    lower += 1
            elif own == 2:
                assert shift == 3
            else:
                assert abs(shift) <= 1
    assert count == 650291 and deletions == 6*count
    assert (upper, tested, most) == (230845, 621318, 2)
    print("PASS six-seat lists", count)
    print("Single-seat deletions", deletions)
    print("Free-seat record predictions", free)
    print("One-private lower and upper cases", lower, upper)
    print("T(R) predictions", tested)
    print("Maximum positions erased", most)


if __name__ == "__main__":
    main()
