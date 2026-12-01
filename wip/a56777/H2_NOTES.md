# Notes on step H2 (shape r^2*s^2*t) of reduction R2.H2.R1.H3.R1

Setting: n = p^2*q, m = r^2*s^2*t, m = n + 12*h with h = 1 or -1, both jump conditions.
Write a = r+s, b = r*s, g = b - p*(a-1) = (r-p)*(s-p) - p*(p-1), N = p^2*(p-1) - 12*h.

Exact relations (checked with sympy, scripts h2_algebra*.py):

* r*s*W = N, where W = p*c(rst) - rst (so W >= 1, and W < p when r*s > p^2).
* (I)  t*g = p*(r-1)*(s-1) - W, equivalently t = p + (p*(p-1)*(a-1) - W)/g.
* (II) t*(g*(a-1) - 3*p*a) = -(g^2 - (a-1)*g - p*(p+1)*(a-1)^2 - p*a^2 - p*a + p^2 + p).
* Eliminating t gives a cubic in g; with s = N/(r*W) and r = p+u it becomes a polynomial
  Q(p, u, W, h) of degree 10 in p whose leading coefficient is x^2 - 3*u with x = u - W.
  On x^2 = 3*u (u = 3*w^2, x = 3*w) the next coefficient is -18*w^2*(6*w^3 - 6*w^2 - 1).
* r divides N, so r = p+u divides u^2*(u+1) + 12*h.

Why it is harder than H1: for every p and every W there are real solutions with
r - p about W + sqrt(3*W), s about p^2/W, t about p^2/(r-p-W). So no inequality
argument can work; a proof must use integrality. In H1 the analogous integrality
(r^2 dividing N) produced a bounded parameter k; here the two parameters (u, x^2-3u)
stay unbounded.

Sub-family x^2 = 3u (u = 3w^2, W = 3w(w-1)): Q has one real root p > 3 for each w and
h, near 3w^3, and it is not an integer for w = 2..40 (h2_curve.py). Its fractional part
cycles with period 4 in w (about .74, .99, .24, .49), so for w = 3 mod 4 it comes within
about 0.01 of an integer: a proof on this sub-family needs the exact next-order term. Off this curve,
x^2 - 3u = c != 0 and Q = 0 needs p about 4*sqrt(3)*u^(5/2)/c.

Second pass (2026-11-30):

* Genuine real family (h2_family2.py, pole-free cubic in r with s = b/r): for p = 1009 it
  exists for W = 1 up to between 200 and 300 (about p/4); r - p grows from 4.8 to about 460.
  x^2 - 3u is below 1 only for W up to about 4 at p = 1009 (in general W up to about
  p^0.4 / 2), so the H1-style pinning covers only a small corner of the family.
* Clean forms: with a = r+s, g = (r-p)(s-p) - p(p-1):
  (t-p)*g = p*(p-1)*(a-1) - W, and g*(g + (a-1)*(t-1)) = p*a*(3t + (p+2)*a - 2p - 1).
  Also W*s = p^2 - (u+1)*p + u*(u+1) - j where j*(p+u) = u^2*(u+1) + 12h.
* Modulo s, the two relations give s | R' with R' linear in p; the quotient is about 6*W*j,
  not bounded, so it does not pin anything. Similar reductions mod p and mod r give
  divisibilities whose quotients are larger still.
* Both r and s should exceed p: every real solution found has r > p, and the expansion of
  phi(m)/m and sigma(m)/m points the same way, but this is not proved yet (the first-order
  terms cancel, so a proof needs the exact relations). If it holds, 1 <= W <= p-1 and g > 0.
* No local obstruction: the three polynomial conditions have solutions mod 5, 7, 8, 9, 16, 32
  (h2_local.py).
* Even with r, s allowed composite, no divisor pair of N gives an integral t for p < 3000
  (h2_formal.py): the condition fails by sparsity, not by an identifiable structure.

Data: shape3_search.py found no p < 10^6 with r*s | N and an integral t > 1 from (I),
so there are not even near-misses in that range.
