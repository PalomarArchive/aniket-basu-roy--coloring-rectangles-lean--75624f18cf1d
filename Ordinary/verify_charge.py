"""Exact checks for the finite charge calculation in Coloring Rectangles.

Python 3.8+ with the standard library suffices. Run python3 verify_charge.py
for the rational calculation or bash check_charge.sh after lake build to
compare it with all 512 values from Lean. No sampling or floating-point
arithmetic is used. The geometry and reduction modulo 256 are proved in the Lean modules.
"""
import argparse
from fractions import Fraction as Rat
from functools import lru_cache

PLUS, MINUS = 1, -1
THETA = {PLUS: 172, MINUS: 375}
SIGNS = (PLUS, MINUS)
D = 94537521000000


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def depth(buckets):
    """Each (a,r) denotes the aligned 2r-cell containing a, initial scale <=r.
    Sum over maximal double cells.
    """
    cells = {(2*r, a//(2*r)) for a, r in buckets}
    return 16 * sum(length for length, i in cells
                    if not any(v > length and (length*i)//v == k
                               for v, k in cells))


def bins(t, d, j, v):
    return {(t-d*(j+i))//v for i in range(-1, 5)}


@lru_cache(None)
def beta(t, d, j, survived, level):
    """Upper bound on the supporting endpoint ratio at one source cell."""
    require(0 <= j <= 4, f"Invalid cell difference {j}")
    if level == 0:
        require(survived, "The base case requires a surviving target")
        if d == PLUS:
            return Rat(3*THETA[d]+1024, THETA[d]-80)
        return Rat(3*THETA[d]+640, THETA[d]-128)

    four, eight = [bins(t, d, j, v) for v in (4, 8)]
    if survived:
        four -= bins(t, d, 0, 4)
        eight -= bins(t, d, 0, 8)
        require(len(four) <= 1 and len(eight) <= 1, "Too many new slots")

    cost = Rat(0)
    for k in four:
        offset = 2+d*(t//4-k)
        require(1 <= offset <= 4, f"Invalid recursive offset {offset}")
        coefficient = 4*(offset+1) if d == PLUS else 32
        cost += 4*(32 + coefficient*beta(t//4, d, offset, True, level-1))
    require(all(abs(k-t//8) <= 1 for k in eight), "Invalid size-eight slot")
    cost += 8*2*depth([(k-2, 1) for k in eight])
    if d == PLUS:
        cost += 8*sum(32 + 4*(3+t//8-k) for k in eight)
    initial = 2 if not survived else 1+2*int(bool(eight))
    return initial + cost/THETA[d]


def total(q, sign):
    i = q + 2*sign
    # Here the unit of length is W/4. A smaller scale than 1 gives an
    # overestimate only for an empty type of source.
    descendants = [(4*(i+j), 2) for j in (-1, 0, 1)]
    equal_plus = [(4*(i-2), 4)]
    all_small = descendants + equal_plus + [(4*(i+2), 2)]
    near = [(4*u*(i//u-2*d), (4 if d == PLUS else 2)*u)
            for u in (2, 4, 8) for d in (PLUS, MINUS)]

    def corner(extra):
        return Rat(depth(all_small + extra)+depth(descendants + extra), 8)

    charge = 2*corner(near) + 2*corner([])
    if sign == PLUS:
        charge += Rat(depth(descendants + equal_plus), 4) + 20
    charge += 2*sum(THETA.values())
    for u in (1, 2, 4, 8):
        t = q//u
        j = 2+t-i//u
        require(0 <= j <= 4, f"Invalid cell difference {j}")
        if j <= 3:
            charge += u*2*(j+1)
            if u < 8:
                charge += u*2*(j+1)*beta(t, PLUS, j, u > 1, 2)
        if u < 8:
            charge += u*16*beta(t, MINUS, 4-j, u > 1, 2)
    return charge


def compare_lean(stream, values):
    """Accept a denominator and then 256 rows of q, scaled plus, scaled minus."""
    if stream.readline().strip() != str(D):
        raise ValueError("Expected Lean's common denominator on the first line")
    for q in range(256):
        fields = stream.readline().split()
        if len(fields) != 3 or int(fields[0]) != q:
            raise ValueError(f"Missing or misordered Lean row at q={q}")
        for sign, value in zip(SIGNS, fields[1:]):
            expected = values[q, sign]
            observed = Rat(int(value), D)
            require(observed == expected,
                    f"Mismatch at q={q}, sign={sign:+d}, "
                    f"Lean gave {observed}, Python gave {expected}")
    if stream.read().strip():
        raise ValueError("Unexpected data after the final Lean row")
    print("Lean and Python agree on all 512 charge coefficients.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", metavar="FILE", type=argparse.FileType("r"),
                        help="compare against output of Compare.lean (- for stdin)")
    args = parser.parse_args()
    values = {(q, d): total(q, d) for q in range(256) for d in SIGNS}
    print("Residues  Sign    Maximizing q    Exact maximum")
    for start in range(0, 256, 64):
        block = range(start, start + 64)
        for d in SIGNS:
            best = max(values[q, d] for q in block)
            indices = [q for q in block if values[q, d] == best]
            print(f"{start:3d}-{start+63:3d}   {d:+d}      {str(indices):15s} {best}")

    peak = max(values.values())
    winners = [case for case in values if values[case] == peak]
    require(peak == Rat(1371713858, 370875) and peak < Rat(18493, 5),
            "The maximum must match the paper and be strictly below 3698.6")
    require(winners == [(112, MINUS), (240, MINUS)], "Incorrect maximizers")
    require(peak * D == 349655349259632000, "Incorrect scaled peak")
    print(f"Maximum over {len(values)} cases = {peak} < 3698.6")

    a, b, c = Rat(18493, 5), Rat(5963, 10), 96
    require(a + b == Rat(42949, 10), "Incorrect starting budget")
    bound = 8590 * (b + c) / b
    require(bound == Rat(8590 * 6923, 5963) and bound < 9973,
            "Incorrect geometric-series coefficient")
    print(f"Coloring coefficient = {bound} < 9973")
    if args.lean is not None:
        compare_lean(args.lean, values)


if __name__ == "__main__":
    main()
