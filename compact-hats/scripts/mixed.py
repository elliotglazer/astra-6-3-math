"""Illustrate Corollary 13.1 by enumerating every deal on small word spaces."""
from itertools import product
from math import lcm, prod


def check(sizes, b):
    # Coordinates are integers in the circle Z/LZ. Seat i has D_i possible words.
    L = lcm(*sizes)
    widths = [L // d for d in sizes]
    end = b * sum(widths)
    targets = []
    start = 0
    for _ in range(b):
        for i, width in enumerate(widths):
            targets.append((i, start % L, width))
            start += width
    if start != end:
        raise ArithmeticError("Wrong interval length")
    total = 0
    low, high = len(targets), 0
    for x in product(*(range(d) for d in sizes)):
        sums = [word * width for word, width in zip(x, widths)]
        t = sum(sums)
        wins = 0
        for i, left, width in targets:
            visible = t - sums[i]
            guesses = [r for r in range(sizes[i]) if (visible + r*width - left) % L < width]
            if len(guesses) != 1:
                raise ArithmeticError("A rule is undefined or ambiguous")
            wins += (x[i] == guesses[0])
        if wins != len(range(t % L, end, L)):
            raise ArithmeticError("Translate count mismatch")
        total += wins
        low, high = min(low, wins), max(high, wins)
    if (low, high) != (end // L, -(-end // L)) or total * L != prod(sizes) * end:
        raise ArithmeticError("Score mismatch")
    return f"words={sizes} length={b} deals={prod(sizes)} scores={low}..{high}"


if __name__ == "__main__":
    for sizes in [(2,), (2, 3, 4), (4, 5, 9), (2, 3, 3, 4), (4, 4, 4, 4)]:
        for length in sorted({1, 2, 5, lcm(*sizes)}):
            print(check(sizes, length))
