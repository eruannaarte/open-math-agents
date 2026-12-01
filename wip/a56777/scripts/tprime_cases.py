#!/usr/bin/env python3
"""Brute-force tests of the case lemmas of T_PRIME.md, in the abstract form in which they are used.

Each lemma is a statement about integers (no primality), with exactly the hypotheses the paper
proof uses.  The script enumerates a box of parameters and reports any counterexample.  It also
checks, on every instance that satisfies the equations, the intermediate claims of the proof.

Run:  python3 tprime_cases.py [bound]      (default bound 60; plain Python, no dependencies)

Numbering follows T_PRIME.md.  Exit status 1 if a counterexample is found.
"""
import sys

B = int(sys.argv[1]) if len(sys.argv) > 1 else 60
FAILS = []


def report(name, bad, examined, extra=""):
    ok = not bad
    print(("PASS " if ok else "FAIL ") + name + "  [%d instances examined]" % examined
          + ((" " + extra) if extra else ""))
    if not ok:
        print("     counterexamples (first 5):", bad[:5])
        FAILS.append(name)


# ---------------------------------------------------------------------------------------------
# Lemma S-i.  p < q, r < s, U1, V1, k >= 1, p >= 2, each of U1, V1 is 1 or >= 4,
#             p + q - 1 = s V1 k,  r + s - 1 = q U1 k.            Claim: impossible.
# ---------------------------------------------------------------------------------------------
bad, cnt = [], 0
vals = [1] + list(range(4, 12))
for p in range(2, B):
    for q in range(p + 1, B):
        for s in range(2, 2 * B):
            if (p + q - 1) % s:
                continue
            rest = (p + q - 1) // s          # = V1 * k
            for V1 in vals:
                if rest % V1:
                    continue
                k = rest // V1
                # r + s - 1 = q U1 k
                for U1 in vals:
                    r = q * U1 * k - s + 1
                    cnt += 1
                    if 1 <= r < s:
                        bad.append((p, q, r, s, U1, V1, k))
report("S-i   (both larger primes repeated)", bad, cnt)

# ---------------------------------------------------------------------------------------------
# Lemma E1 (used for shape (ii) with a = 1 and, mirrored, for shape (iii) with c = 1).
#   p >= 2, q >= p + 2, r >= 2, s >= 1, v' >= 1, w' >= 1, (w' = 1 or w' >= 3), k >= 1 odd,
#   (q-1) v' = v - 1,  (r-1) w' = w - 1,  p + q - 1 = w k,  r + s - 1 = v k,
#   2v + (p+1) v' = 2w + (s+1) w'.                                  Claim: impossible.
# ---------------------------------------------------------------------------------------------
bad, cnt, cnt_eq = [], 0, 0
for p in range(2, B):
    for q in range(p + 2, B):
        for r in range(2, B):
            for w1 in [1] + list(range(3, 12)):
                w = (r - 1) * w1 + 1
                if (p + q - 1) % w:
                    continue
                k = (p + q - 1) // w
                if k % 2 == 0:
                    continue
                for v1 in range(1, 12):
                    v = (q - 1) * v1 + 1
                    s = v * k - r + 1
                    if s < 1:
                        continue
                    cnt += 1
                    if 2 * v + (p + 1) * v1 == 2 * w + (s + 1) * w1:
                        cnt_eq += 1
                        bad.append((p, q, r, s, v, v1, w, w1, k))
report("E1    (E-equation, simple smaller prime against a repeated one)", bad, cnt)

# The same lemma without the hypothesis "k odd" is false; record one witness so that the hypothesis
# is known to be needed.
wit = None
for p in range(2, 30):
    for q in range(p + 2, 30):
        for r in range(2, 30):
            w1 = 1
            w = r
            if (p + q - 1) % w:
                continue
            k = (p + q - 1) // w
            for v1 in range(1, 6):
                v = (q - 1) * v1 + 1
                s = v * k - r + 1
                if s >= 1 and 2 * v + (p + 1) * v1 == 2 * w + (s + 1) * w1:
                    wit = (p, q, r, s, v, v1, w, w1, k)
print("note  E1 without 'k odd' has integer solutions, e.g. (p,q,r,s,v,v',w,w',k) =", wit)

# ---------------------------------------------------------------------------------------------
# Lemma SQ (shape (ii) with a >= 2, t = 12; shape (iii) with c >= 2, t = -12).
#   p, q, r odd, 5 <= p < q, 5 <= r, r != p, r != q, (w = r or w >= r^2), k >= 1, p + q - 1 = w k,
#   T >= 1, (T = 1 or T >= p), t = 12 or -12,
#   p q T (r (p+q-1) - p q) = r w (r-1) + t.              Claim: T = 1, r < p and w = r.
# ---------------------------------------------------------------------------------------------
bad, cnt, sols = [], 0, 0
for p in range(5, B, 2):
    for q in range(p + 2, 2 * B, 2):
        S = p + q - 1
        for r in range(5, 4 * B, 2):
            if r == p or r == q:
                continue
            W = r * S - p * q
            if W <= 0:
                continue
            ws = [r] + [x for x in range(r * r, S + 1) if S % x == 0]
            for w in ws:
                if S % w:
                    continue
                for t in (12, -12):
                    cnt += 1
                    rhs = r * w * (r - 1) + t
                    if rhs % (p * q * W):
                        continue
                    T = rhs // (p * q * W)
                    if T == 1 or T >= p:
                        sols += 1
                        if not (T == 1 and r < p and w == r):
                            bad.append((p, q, r, w, T, t))
report("SQ    (both primes repeated on one side: forces a square)", bad, cnt,
       "(%d of them satisfy the equation)" % sols)

# ---------------------------------------------------------------------------------------------
# Lemma S-iv.  p, r odd >= 5, p != r, u in {p, p^2, p^3, ...}, w in {r, r^2, r^3, ...}, k >= 1,
#   q = w k - p + 1 > p,  s = u k - r + 1 > r,
#   (4)  u w k (p - r) = (p-1) p u - (r-1) r w - 12
#   (6)  k ((p-1) u - (r-1) w) = (p - r)(p u + r w - 1) - 12.          Claim: impossible.
# Intermediate claims checked on every solution of (4):
#   p > r  =>  w = r and u in {p, p^2};      p < r  =>  u = p and w in {r, r^2}.
# ---------------------------------------------------------------------------------------------
bad, bad_mid, cnt4, cnt_all = [], [], 0, 0
PB = max(B, 200)
for p in range(5, PB, 2):
    for r in range(5, PB, 2):
        if p == r:
            continue
        for i in range(1, 5):
            u = p ** i
            for j in range(1, 5):
                w = r ** j
                cnt_all += 1
                num = (p - 1) * p * u - (r - 1) * r * w - 12
                den = u * w * (p - r)
                if num % den:
                    continue
                k = num // den
                if k < 1:
                    continue
                q = w * k - p + 1
                s = u * k - r + 1
                if q <= p or s <= r:
                    continue
                cnt4 += 1
                if p > r and not (j == 1 and i in (1, 2)):
                    bad_mid.append((p, r, i, j, k))
                if p < r and not (i == 1 and j in (1, 2)):
                    bad_mid.append((p, r, i, j, k))
                if k * ((p - 1) * u - (r - 1) * w) == (p - r) * (p * u + r * w - 1) - 12:
                    bad.append((p, r, i, j, k, q, s))
report("S-iv  exponents forced by (4): (a,c) in {(2,2),(3,2)} if p > r, {(2,2),(2,3)} if p < r", bad_mid, cnt_all,
       "(%d of them satisfy (4) with q > p, s > r)" % cnt4)
report("S-iv  (4) and (6) together", bad, cnt_all)

# Does (4) alone have solutions with q > p, s > r?  The paper proof uses (6) for this shape; this
# search (odd p, r below 400, exponent pairs (2,2), (3,2), (2,3)) reports what it finds.
some = []
for p in range(5, 400, 2):
    for r in range(5, 400, 2):
        if p == r:
            continue
        for (i, j) in ((1, 1), (2, 1), (1, 2)):
            u, w = p ** i, r ** j
            num = (p - 1) * p * u - (r - 1) * r * w - 12
            den = u * w * (p - r)
            if num % den == 0 and num // den >= 1:
                k = num // den
                q, s = w * k - p + 1, u * k - r + 1
                if q > p and s > r:
                    some.append((p, r, i + 1, j + 1, k, q, s))
print("note  integer solutions of (4) with q > p, s > r, p, r odd < 400 (p, r, a, c, k, q, s):", some[:8],
      "... %d in all" % len(some))

# ---------------------------------------------------------------------------------------------
# Lemma N (shared prime 3).  q, s >= 5, exponents a, b, c, d >= 1, a + b >= 3, c + d >= 3,
#   min(a, c) = 1,  U = 3^(a-1) q^(b-1), V = 3^(c-1) s^(d-1),
#   U (q + 2) = V (s + 2)  and  U q + 4 = V s.
#   Claim: a >= 2, b = 1, c = 1, d = 2, s = q + 2, 3^(a-1) = q + 4.
# ---------------------------------------------------------------------------------------------
bad, cnt = [], 0
for q in range(5, 6 * B):
    for a in range(1, 8):
        for b in range(1, 5):
            if a + b < 3:
                continue
            U = 3 ** (a - 1) * q ** (b - 1)
            V = U - 2                      # forced; checked symbolically in tprime_identities.py
            if V <= 0:
                continue
            if (U * q + 4) % V:
                continue
            s = (U * q + 4) // V
            if s < 5 or U * (q + 2) != V * (s + 2):
                continue
            # find exponents c, d with V = 3^(c-1) s^(d-1)
            for c in range(1, 8):
                for d in range(1, 5):
                    if c + d < 3 or min(a, c) != 1:
                        continue
                    if V == 3 ** (c - 1) * s ** (d - 1):
                        cnt += 1
                        if not (a >= 2 and b == 1 and c == 1 and d == 2 and s == q + 2 and 3 ** (a - 1) == q + 4):
                            bad.append((q, s, a, b, c, d))
report("N     (shared prime 3: only the family n = 3^a q, m = 3 (q+2)^2, 3^(a-1) = q + 4)", bad, cnt)

# ---------------------------------------------------------------------------------------------
# Lemma A (n = p^a).  p odd, p >= 17, X >= p^2, Y >= 1, L >= 2:
#   (p-1) Y = X (p-13) + 12  and  L Y = p X + 12.                     Claim: impossible.
#   (For p <= 11 the right side of the first equation is negative; p = 13 gives Y = 1.)
#   "p odd" is needed: p = 18, X = 528, Y = 156, L = 61 satisfies both equations.
#   Between 13 and 17 the odd number p = 15 has solutions too (X = 267, Y = 39, L = 103), which is
#   why the Lean lemma assumes p != 15; a prime p > 13 is at least 17.
# ---------------------------------------------------------------------------------------------
assert 17 * 156 == 528 * 5 + 12 and 61 * 156 == 18 * 528 + 12
assert 14 * 39 == 267 * 2 + 12 and 103 * 39 == 15 * 267 + 12
bad, cnt = [], 0
for p in range(17, 400, 2):
    # X only needs to be >= p^2; the bound g X + 12 <= 156 (g + 12) of the proof makes larger X impossible,
    # so the enumeration is complete up to that bound.
    g = p - 13
    Xmax = (156 * (g + 12) - 12) // g
    for X in range(p * p, Xmax + 1):
        num = X * (p - 13) + 12
        if num % (p - 1):
            continue
        Y = num // (p - 1)
        cnt += 1
        if (p * X + 12) % Y == 0:
            bad.append((p, X, Y, (p * X + 12) // Y))
report("A     (n a prime power: no l, Y with (p-1) Y = X (p-13) + 12 and l Y = p X + 12)", bad, cnt)

# ---------------------------------------------------------------------------------------------
# Step tests.  The equations of SQ and S-iv have no solutions at all in the boxes above, so the
# lemmas hold there vacuously.  The inequalities their proofs rest on are tested here on every
# point of a box, without the equations.
# ---------------------------------------------------------------------------------------------
SB = max(B, 80)

# SQ-alpha-1: r < p < q odd, w >= r^2, w k = p + q - 1  =>  W = r (p+q-1) - p q <= 0.
bad, cnt = [], 0
for r in range(5, SB, 2):
    for p in range(r + 2, 6 * SB, 2):
        for q in range(p + 2, 6 * SB, 2):
            S = p + q - 1
            if S >= r * r and any(S % x == 0 for x in range(r * r, S + 1)):
                cnt += 1
                if r * S - p * q > 0:
                    bad.append((p, q, r))
report("SQ-alpha-1  r < p < q and some w >= r^2 dividing p + q - 1 force W <= 0", bad, cnt)

# SQ-alpha-2: r < p < q odd, W >= 1  =>  p^2 q > r^3 > r^2 (r-1) + 12   (so U = p q T with T >= p is too big).
bad, cnt = [], 0
for r in range(5, SB, 2):
    for p in range(r + 2, 4 * SB, 2):
        for q in range(p + 2, 4 * SB, 2):
            cnt += 1
            if not (p * p * q > r ** 3 > r * r * (r - 1) + 12):
                bad.append((p, q, r))
report("SQ-alpha-2  p^2 q > r^3 > r^2 (r-1) + 12 for 5 <= r < p < q", bad, cnt)

# SQ-beta: p < r < q odd, U >= p q, w <= p + q - 1  =>  U W > r w (r-1) + 12  (tested with U = p q, w = p + q - 1).
bad, cnt = [], 0
for p in range(5, SB, 2):
    for r in range(p + 2, 3 * SB, 2):
        for q in range(r + 2, 5 * SB, 2):
            cnt += 1
            W = r * (p + q - 1) - p * q
            if not (p * q * W > r * (p + q - 1) * (r - 1) + 12):
                bad.append((p, q, r))
report("SQ-beta     p < r < q: p q W > r (p+q-1) (r-1) + 12", bad, cnt)

# SQ-gamma: p < q < r odd, r = p + q - 1 forced (w = r, k = 1)  =>  p q (r^2 - p q) > r^3 - r^2 + 12.
bad, cnt = [], 0
for p in range(5, 6 * SB, 2):
    for q in range(p + 2, 6 * SB, 2):
        r = p + q - 1
        cnt += 1
        if not (p * q * (r * r - p * q) > r ** 3 - r * r + 12):
            bad.append((p, q, r))
report("SQ-gamma    q < r = p + q - 1: p q (r^2 - p q) > r^3 - r^2 + 12", bad, cnt)

# S-iv-c: 5 <= r < p odd, w >= r^2, k >= 1, w k >= 2 p + 1  =>  w k (p - r) >= p (p - 1)
#         (then (4) fails, because its right side is less than (p-1) p u).
bad, cnt = [], 0
for r in range(5, SB, 2):
    for p in range(r + 2, 12 * SB, 2):
        wk = max(r * r, 2 * p + 1)          # the smallest admissible value of w k
        cnt += 1
        if not (wk * (p - r) >= p * (p - 1)):
            bad.append((p, r))
report("S-iv-c      r < p, w >= r^2, w k >= 2p + 1: w k (p - r) >= p (p - 1)", bad, cnt)

# S-iv-d: 5 <= r < p: r^3 - r^2 + 12 < p^3 (so u <= (r-1) r^2 + 12 forces u in {p, p^2});
#         mirror 5 <= p < r: p^3 - p^2 - 12 < r^3.
bad, cnt = [], 0
for r in range(5, 4 * SB, 2):
    for p in range(r + 2, 4 * SB, 2):
        cnt += 1
        if not (r ** 3 - r * r + 12 < p ** 3):
            bad.append((p, r))
report("S-iv-d      r < p: r^3 - r^2 + 12 < p^3", bad, cnt)

# S-iv-f: a = 3, c = 2, p = r + d: 0 < Num < Den;  mirror a = 2, c = 3, r = p + d: 0 < Num' < Den'.
bad, cnt = [], 0
for r in range(5, 6 * SB, 2):
    for d in range(2, 6 * SB, 2):
        p = r + d
        Den = (p - 1) * p * p - (r - 1) * r
        Num = d * (2 * r * r + p * p - r - 1) - 12
        cnt += 1
        if not (0 < Num < Den):
            bad.append(("a=3,c=2", p, r))
        # mirror: smaller prime is p_, larger r_ = p_ + d
        p_, r_ = r, r + d
        Den2 = (r_ - 1) * r_ * r_ - (p_ - 1) * p_
        Num2 = d * (2 * p_ * p_ + r_ * r_ - p_ - 1) + 12
        if not (0 < Num2 < Den2):
            bad.append(("a=2,c=3", p_, r_))
report("S-iv-f      0 < Num < Den and 0 < Num' < Den'", bad, cnt)

print()
if FAILS:
    print("FAILED:", "; ".join(FAILS))
    sys.exit(1)
print("all case checks passed (bound %d)" % B)
