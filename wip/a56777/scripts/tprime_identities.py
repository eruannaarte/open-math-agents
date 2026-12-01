#!/usr/bin/env python3
"""Symbolic and numeric checks of the identities used in T_PRIME.md.

Run:  python3 tprime_identities.py        (needs sympy)

Every check prints PASS or FAIL; the script exits with status 1 if anything fails.
Numbering follows T_PRIME.md.
"""
import sys
from itertools import product
from sympy import symbols, expand, factor, simplify, totient, divisor_sigma, primerange, Rational

FAILS = []


def report(name, ok, extra=""):
    print(("PASS " if ok else "FAIL ") + name + ((" : " + extra) if extra else ""))
    if not ok:
        FAILS.append(name)


def sig_pp(x, e):
    """sigma(x^e) for e >= -1, with sigma(x^-1) = 0."""
    return sum(x ** i for i in range(e + 1)) if e >= 0 else 0


# ---------------------------------------------------------------------------------------------
# (I1) Prime powers: Delta(l^k) = l^(k-1), and sigma + phi - 2N = sigma(l^(k-2)) + ... numerically
# ---------------------------------------------------------------------------------------------
ok = True
for l in primerange(3, 60):
    for k in range(1, 7):
        N = l ** k
        if N * N - divisor_sigma(N) * totient(N) != l ** (k - 1):
            ok = False
        # (l - 1) * (sigma + phi - 2N) = l^(k-1) - 1
        if (l - 1) * (divisor_sigma(N) + totient(N) - 2 * N) != l ** (k - 1) - 1:
            ok = False
report("I1  prime power: N^2 - sigma*phi = l^(k-1) and (l-1)(sigma+phi-2N) = l^(k-1)-1", ok)

# ---------------------------------------------------------------------------------------------
# (I2) Two primes N = x^al * y^be, U = x^(al-1) y^(be-1):
#      cototient  N - phi = U (x + y - 1)
#      Delta      N^2 - sigma*phi = U (x^(al+1) + y^(be+1) - 1)
#      E          sigma + phi - 2N = 2U + (x+1) u v' + (y+1) u' v + u' v'
#                 with u = x^(al-1), v = y^(be-1), u' = sigma(x^(al-2)), v' = sigma(y^(be-2))
# ---------------------------------------------------------------------------------------------
ok_c = ok_d = ok_e = True
primes = list(primerange(3, 40))
for x in primes:
    for y in primes:
        if x == y:
            continue
        for al, be in product(range(1, 5), repeat=2):
            N = x ** al * y ** be
            U = x ** (al - 1) * y ** (be - 1)
            ph, sg = int(totient(N)), int(divisor_sigma(N))
            if N - ph != U * (x + y - 1):
                ok_c = False
            if N * N - sg * ph != U * (x ** (al + 1) + y ** (be + 1) - 1):
                ok_d = False
            u, v = x ** (al - 1), y ** (be - 1)
            u1, v1 = sig_pp(x, al - 2), sig_pp(y, be - 2)
            if sg + ph - 2 * N != 2 * U + (x + 1) * u * v1 + (y + 1) * u1 * v + u1 * v1:
                ok_e = False
            if (x - 1) * u1 != u - 1 or (y - 1) * v1 != v - 1:
                ok_e = False
report("I2a two primes: N - phi = U (x + y - 1)", ok_c)
report("I2b two primes: N^2 - sigma*phi = U (x^(al+1) + y^(be+1) - 1)", ok_d)
report("I2c two primes: sigma + phi - 2N = 2U + (x+1) u v' + (y+1) u' v + u' v'", ok_e)

# ---------------------------------------------------------------------------------------------
# (A) n = p^a.  With X = p^(a-1): Delta(n+12) = X - 12 (X-1)/(p-1), and if n + 12 = l^k then
#     l^(k-1) (p-1) = X (p-13) + 12, and with l = p + 12 + t:  X (156 - t (p-13)) = 156 + 12 t.
# ---------------------------------------------------------------------------------------------
p, X, t, L, Y = symbols("p X t L Y")
# sigma(n) (p-1) = p^2 X - 1, phi(n) = X (p-1), n = p X ; m = n + 12, sigma(m) = sigma(n)+12, phi(m)=phi(n)+12
sig_n = (p ** 2 * X - 1) / (p - 1)
phi_n = X * (p - 1)
n_ = p * X
delta_m = (n_ + 12) ** 2 - (sig_n + 12) * (phi_n + 12)
report("A1  Delta(m) = X - 12 (X-1)/(p-1)", simplify(delta_m - (X - 12 * (X - 1) / (p - 1))) == 0)
# m = L * Y with Y = l^(k-1), L = l:  Delta(m) = Y.   Y (p-1) = X (p-13) + 12 and L Y = p X + 12.
# Eliminate Y:  (p X + 12)(p - 1) = L (X (p-13) + 12);  with L = p + 12 + t:
lhs = (p * X + 12) * (p - 1) - (p + 12 + t) * (X * (p - 13) + 12)
report("A2  (pX+12)(p-1) - (p+12+t)(X(p-13)+12) = X(156 - t(p-13)) - 156 - 12t",
       expand(lhs - (X * (156 - t * (p - 13)) - 156 - 12 * t)) == 0)
# the two surviving cases
ok = True
for pp, XX in ((17, 289), (19, 361)):
    sols = [tt for tt in range(0, 200) if XX * (156 - tt * (pp - 13)) == 156 + 12 * tt]
    if sols:
        ok = False
report("A3  p = 17, X = 289 and p = 19, X = 361: no integer t", ok)

# ---------------------------------------------------------------------------------------------
# (B) m = r^c (prime power), n = m - 12 with two distinct primes: (r-1)(sigma(n) phi(n) + n - n^2)
#     = X r^2 - 2 X r - 11 X - 12 r + 24 with X = r^(c-1).
# ---------------------------------------------------------------------------------------------
r = symbols("r")
sig_m = (r ** 2 * X - 1) / (r - 1)
phi_m = X * (r - 1)
m_ = r * X
expr = (r - 1) * ((sig_m - 12) * (phi_m - 12) + (m_ - 12) - (m_ - 12) ** 2)
report("B1  (r-1)(sigma(n)phi(n) + n - n^2) = X r^2 - 2 X r - 11 X - 12 r + 24",
       expand(simplify(expr) - (X * r ** 2 - 2 * X * r - 11 * X - 12 * r + 24)) == 0)

# ---------------------------------------------------------------------------------------------
# (N) Shared prime 3:  n = 3^a q^b, m = 3^c s^d.   U (q+2) = V (s+2) and U q + 4 = V s  =>  V = U - 2.
#     Final family: n = 3^a q, m = 3 s^2, s = q + 2, 3^(a-1) = q + 4:
#     2 (sigma(m) - sigma(n) - 12) = -(q^2 + 4 q + 3).
# ---------------------------------------------------------------------------------------------
q, s, U, V = symbols("q s U V")
report("N1  U(q+2) - V(s+2) - (U q + 4 - V s) = 2U - 4 - 2V",
       expand(U * (q + 2) - V * (s + 2) - (U * q + 4 - V * s) - (2 * U - 4 - 2 * V)) == 0)
sig_n3 = (9 * (q + 4) - 1) / 2 * (q + 1)          # sigma(3^a) = (3^(a+1) - 1)/2, 3^(a-1) = q + 4
sig_m3 = 4 * ((q + 2) ** 2 + (q + 2) + 1)
report("N2  2(sigma(m) - sigma(n) - 12) = -(q^2 + 4q + 3) on the family",
       expand(2 * (sig_m3 - sig_n3 - 12) + (q ** 2 + 4 * q + 3)) == 0)
ok = True
for a in range(2, 12):
    qq = 3 ** (a - 1) - 4
    ss = qq + 2
    nn, mm = 3 ** a * qq, 3 * ss ** 2
    if mm - nn != 12:
        ok = False
    # the cototient formula holds whether or not q, s are prime
    if 3 ** (a - 1) * (qq + 2) != ss * (ss + 2):
        ok = False
report("N3  family n = 3^a (3^(a-1) - 4), m = 3 (3^(a-1) - 2)^2: m - n = 12 and equal cototient formulas", ok)

# ---------------------------------------------------------------------------------------------
# (S) Shapes with all four primes distinct.  k = (p+q-1)/V = (r+s-1)/U.
# ---------------------------------------------------------------------------------------------
k, u, w, a_, b_ = symbols("k u w a b")
# shape (ii): m = r^c s, V = r^(c-1) = w, n = U p q.   s = U k - r + 1, p + q - 1 = w k.
# U p q + 12 = r w s   <=>   U (r w k - p q) = r w (r - 1) + 12
report("S-ii-1  U p q + 12 - r w (U k - r + 1) = -(U (r w k - p q) - r w (r-1) - 12)",
       expand(U * p * q + 12 - r * w * (U * k - r + 1) + (U * (r * w * k - p * q) - r * w * (r - 1) - 12)) == 0)
# with w k = p + q - 1:  r w k - p q = r (r-1) - (p-r)(q-r)
report("S-ii-2  r (p+q-1) - p q = r (r-1) - (p-r)(q-r)",
       expand(r * (p + q - 1) - p * q - (r * (r - 1) - (p - r) * (q - r))) == 0)
# shape (iv): n = p^a q, m = r^c s, u = p^(a-1), w = r^(c-1), q = w k - p + 1, s = u k - r + 1
qk = w * k - p + 1
sk = u * k - r + 1
e1 = p * u * qk + 12 - r * w * sk
report("S-iv-1 (4)  p u q + 12 - r w s = u w k (p - r) - ((p-1) p u - (r-1) r w - 12)",
       expand(e1 - (u * w * k * (p - r) - ((p - 1) * p * u - (r - 1) * r * w - 12))) == 0)
# E(n) = 2u + (q+1) u', (p-1) u' = u - 1 ;  E(m) = 2w + (s+1) w', (r-1) w' = w - 1
E_n = 2 * u + (qk + 1) * (u - 1) / (p - 1)
E_m = 2 * w + (sk + 1) * (w - 1) / (r - 1)
Eeq = expand(simplify((E_n - E_m) * (p - 1) * (r - 1)))
four = u * w * k * (p - r) - ((p - 1) * p * u - (r - 1) * r * w - 12)       # = 0 by (4)
six = k * ((p - 1) * u - (r - 1) * w) - ((p - r) * (p * u + r * w - 1) - 12)    # claimed (6)
report("S-iv-2 (6)  (p-1)(r-1)(E(n) - E(m)) = six - four, so (4) and E(n) = E(m) give k D = (p-r)(pu + rw - 1) - 12",
       expand(Eeq + four - six) == 0)
# a = c = 2 (u = p, w = r):  (4) - (6) gives  k (p-r)(p-1)(r-1) = (p-r)(p-1)(r-1)
f22 = four.subs({u: p, w: r})
s22 = six.subs({u: p, w: r})
report("S-iv-3  a = c = 2: four - six = (k - 1)(p - r)(p - 1)(r - 1)",
       expand(f22 - s22 - (k - 1) * (p - r) * (p - 1) * (r - 1)) == 0)
# a = 3, c = 2 (u = p^2, w = r), p = r + d:  six = (k - d) Den - Num
d = symbols("d")
Den = (p - 1) * p ** 2 - (r - 1) * r
Num = d * (2 * r ** 2 + p ** 2 - r - 1) - 12
s32 = six.subs({u: p ** 2, w: r})
report("S-iv-4  a = 3, c = 2: six = (k - d) Den - Num  (d = p - r)",
       expand((s32 - ((k - d) * Den - Num)).subs(p, r + d)) == 0)
report("S-iv-5  a = 3, c = 2: Den - Num = r (r-1)^2 + (r-1) d (d-1) + 12",
       expand((Den - Num).subs(p, r + d) - (r * (r - 1) ** 2 + (r - 1) * d * (d - 1) + 12)) == 0)
# a = 2, c = 3 (u = p, w = r^2), r = p + d:  six = -((k - d) Den' - Num')
Den2 = (r - 1) * r ** 2 - (p - 1) * p
Num2 = d * (2 * p ** 2 + r ** 2 - p - 1) + 12
s23 = six.subs({u: p, w: r ** 2})
report("S-iv-6  a = 2, c = 3: six = -((k - d) Den' - Num')  (d = r - p)",
       expand((s23 + ((k - d) * Den2 - Num2)).subs(r, p + d)) == 0)
report("S-iv-7  a = 2, c = 3: Den' - Num' = p (p-1)^2 + (p-1) d (d-1) - 12",
       expand((Den2 - Num2).subs(r, p + d) - (p * (p - 1) ** 2 + (p - 1) * d * (d - 1) - 12)) == 0)

# shapes (ii)/(iii), the E-equation.  n = p q^b (a = 1): E(n) = 2U + (p+1) v', U = q^(b-1), (q-1) v' = U - 1.
# m = r^c s: E(m) = 2w + (s+1) w' = (U k + 1) w' + w + 1 with s = U k - r + 1 and (r-1) w' = w - 1.
wp = symbols("wp")
report("S-ii-3  2w + (Uk - r + 2) w' = (Uk + 1) w' + w + 1 when (r-1) w' = w - 1",
       expand((2 * w + (U * k - r + 2) * wp - ((U * k + 1) * wp + w + 1)).subs(w, (r - 1) * wp + 1)) == 0)

print()
if FAILS:
    print("FAILED:", ", ".join(FAILS))
    sys.exit(1)
print("all identity checks passed")
