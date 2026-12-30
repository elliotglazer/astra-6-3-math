"""Generate the tables through order five and check the defining laws directly."""

import json


def generate(n):
    table = [list(range(n))] + [[0] * n for _ in range(n - 1)]
    for a in range(n - 1, 0, -1):
        for b in range(1, n):
            table[a][b] = table[table[a][b - 1]][(a + 1) % n]
    return table


def check(table, n):
    if len(table) != n or any(len(row) != n for row in table):
        raise ValueError("wrong shape")
    if any(type(x) is not int or not 0 <= x < n for row in table for x in row):
        raise ValueError("invalid entry")
    for a, row in enumerate(table):
        if row[1 % n] != (a + 1) % n:
            raise ValueError("successor")
        for b in range(n):
            for c in range(n):
                if row[table[b][c]] != table[row[b]][row[c]]:
                    raise ValueError("left distributivity")


def main():
    table = generate(32)
    check(table, 32)
    row = table[1]
    values = [row[i] for i in (1, 2, 3, 4)]
    if values != [2, 12, 14, 16]:
        raise ValueError("wrong first row")
    print(json.dumps({"order": 5, "row": 1, "columns_1_to_4": values}))
    table[1][4] = 0
    try:
        check(table, 32)
    except ValueError as failure:
        if str(failure) != "left distributivity":
            raise
        print("Corrupted entry rejected by left distributivity check.")
    else:
        raise RuntimeError("accepted a corrupted table")


if __name__ == "__main__":
    main()
