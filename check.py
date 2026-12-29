"""Small exact checks of bundle choices. Uses only in-memory integer operations."""
from itertools import permutations, product


def require(condition):
    if not condition:
        raise AssertionError("bundle-choice regression failed")


def subsets(mask):
    current = mask
    while True:
        yield current
        if current == 0:
            return
        current = (current - 1) & mask


def three_items():
    # Ground truth: compute the entire image of all strict rankings of 8 bundles.
    feasible = tuple(tuple(subsets(menu)) for menu in range(8))
    rational = {tuple(max(row, key=ranking.__getitem__) for row in feasible)
                for ranking in permutations(range(8))}
    # Independent test: search for a nonempty balanced packet of changed rows.
    # A simple cycle suffices; check possible next bundles by bit-set closure.
    accepted = set()
    count = 0
    for rule in product(*feasible):
        count += 1
        reach = [0] * 8
        for a, row in zip(rule, feasible):
            for b in row:
                if a != b:
                    reach[a] |= 1 << b
        for middle in range(8):
            for a in range(8):
                if reach[a] & (1 << middle):
                    reach[a] |= reach[middle]
        if all(not (v & (1 << a)) for a, v in enumerate(reach)):
            accepted.add(rule)
    require(count == 4096 and accepted == rational)
    print("Three items:", count, "rules; 40320 rankings;", len(accepted),
          "rational rules; exact agreement")


def moments(rows, n, k):
    return tuple(sum((bundle & s) == s for bundle in rows)
                 for s in range(1 << n) if s.bit_count() <= k)


def parity(n, h):
    switch = 1 << (h - 1)
    ordinary = switch - 1
    active = 2 * switch - 1
    scale = 1 << n

    def score(a):
        even = 1 - ((a & active).bit_count() % 2)
        head = (n + 1) * (even - (a & ~active).bit_count())
        tail = sum(scale >> (i + 1) for i in range(n) if a & (1 << i))
        return scale * (head + (a & ordinary).bit_count()) + tail

    values = [score(a) for a in range(1 << n)]
    require(len(set(values)) == len(values))
    # Recover monomial coefficients by Boolean lattice inversion.
    coef = values[:]
    for i in range(n):
        bit = 1 << i
        for a in range(1 << n):
            if a & bit:
                coef[a] -= coef[a ^ bit]
    require(max(i.bit_count() for i, c in enumerate(coef) if c) == h)
    winners = [max(subsets(y), key=values.__getitem__) for y in range(1 << n)]
    good = {a for a in range(active + 1) if a.bit_count() % 2 == 0}
    require(set(winners) == good and len(good) == switch)
    require(all(winners[a] == a for a in good))
    left, right = [], []
    for t in range(switch):
        y = t | switch
        a = winners[y]
        b = a ^ switch
        require(a & ordinary == t and b & y == b and values[a] > values[b])
        left.append(a)
        right.append(b)
    require(set(left) == good)
    require(moments(left, n, h - 1) == moments(right, n, h - 1))
    require(moments(left, n, h) != moments(right, n, h))


def main():
    three_items()
    count = 0
    for n in range(1, 9):
        for h in range(1, n + 1):
            parity(n, h)
            count += 1
    print("Parity:", count, "full-domain cases; degree, range and joint counts verified")


if __name__ == "__main__":
    main()
