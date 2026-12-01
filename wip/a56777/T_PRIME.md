# T': at most two distinct primes on both sides. Complete argument

Written 2026-12-01 in the cloud session. Continues `TWO_LENSES_2026-12-01.md`, section 4.

**Statement (T').** There is no odd `n` such that, with `m = n + 12`,

    phi(m) = phi(n) + 12,   sigma(m) = sigma(n) + 12,
    omega(n) <= 2,  omega(m) <= 2,  Omega(n) >= 3,  Omega(m) >= 3

(`omega` counts distinct primes, `Omega` counts prime factors with multiplicity).

**Status.** Proved below in every case; nothing is left open. One step uses that `n` and `m`
are not perfect squares, which follows from the sigma condition (section 5.5) and is an explicit
assumption of the step R1.H1.R1.H3.

**Checks.** Every identity is verified symbolically in `scripts/tprime_identities.py`. Every case
lemma is stated in section 7 as a statement about integers with exactly the hypotheses its proof
uses, and is tested by brute force in `scripts/tprime_cases.py`. `scripts/tprime_search.c` is an
exhaustive search for T' itself; results in section 8.

## 1. Notation and the three shared quantities

For a positive integer `N` put

    c(N) = N - phi(N)                 (cototient)
    E(N) = sigma(N) + phi(N) - 2N
    Delta(N) = N^2 - sigma(N) phi(N)

If `m = n + 12`, `phi(m) = phi(n) + 12` and `sigma(m) = sigma(n) + 12`, then

    c(m) = c(n)   and   E(m) = E(n).                                            (1.1)

The first uses `phi` and `m - n`, the second uses all three. These two equations and
`m = n + 12` are the whole input.

Formulas (identities I1, I2 of the script).

* Prime power `N = x^al`, `u = x^(al-1)`: `phi(N) = u (x-1)`, `(x-1) sigma(N) = x^2 u - 1`,
  `Delta(N) = u`.
* Two primes `N = x^al y^be`. Put `u = x^(al-1)`, `v = y^(be-1)`, `U = u v`,
  `u' = sigma(x^(al-2))`, `v' = sigma(y^(be-2))`, with the convention `sigma(x^(-1)) = 0`. Then
  `(x-1) u' = u - 1`, `(y-1) v' = v - 1`, and

      c(N) = U (x + y - 1)                                                      (1.2)
      E(N) = 2U + (x+1) u v' + (y+1) u' v + u' v'                               (1.3)

  In particular, when `x` occurs once (`al = 1`, `u = 1`, `u' = 0`):

      E(x y^be) = 2v + (x+1) v'.                                                (1.4)

  If `be >= 2` then `v >= y` and `v' >= 1`; `v' = 1` exactly when `be = 2`, and `v' >= y + 1`
  when `be >= 3`.
* (F) For every `N`, `sigma(N) phi(N) <= N^2`. If `N` has two distinct prime factors, then
  `Delta(N) >= N`. (This is `two_primes` in the Lean files of this folder.)

## 2. A prime power at either end

**A. `n = p^a` with `a >= 3`, any `m` with `Omega(m) >= 3`.** Put `X = p^(a-1) >= p^2`. From the
jump conditions (identity A1)

    (p-1) Delta(m) = X (p-13) + 12.

So `Delta(m) <= X < m`, and by (F) `m` has only one prime: `m = l^k`, `k >= 3`,
`Delta(m) = Y := l^(k-1)`. Hence

    (p-1) Y = X (p-13) + 12,      l Y = p X + 12.                               (2.1)

* `p <= 11`: the right side of the first equation is negative (`X >= p^2`).
* `p = 13`: `Y = 1`, so `k = 1`, against `k >= 3`.
* `p >= 17`: put `g = p - 13 >= 4` and `t = l - p - 12`. Eliminating `Y` from (2.1) gives
  `t (g X + 12) = 156 (X - 1)` (identity A2), and therefore

      (156 - g t)(g X + 12) = 156 (g + 12).

  The right side is positive, so `156 - g t >= 1` and `g X + 12 <= 156 (g + 12)`. With
  `X >= (g+13)^2` this reads `g^3 + 26 g^2 + 13 g <= 1860`, so `g <= 7` and `p` is 17 or 19.
  For `p = 17` the equation is `(39 - t)(X + 3) = 156` with `X + 3 >= 292`; for `p = 19` it is
  `(26 - t)(X + 2) = 78` with `X + 2 >= 363`. Both are impossible.

(That `p` is an odd prime is used: `(p, X, Y, l) = (18, 528, 156, 61)` and `(15, 267, 39, 103)`
satisfy (2.1). The second is why the Lean lemma `case_A` carries the hypothesis `p ≠ 15`.)

**B. `m = r^c` with `c >= 3`, `n` with two distinct prime factors.** Put `X = r^(c-1)`.
By (F), `sigma(n) phi(n) + n <= n^2`. But (identity B1)

    (r-1)(sigma(n) phi(n) + n - n^2) = X r^2 - 2 X r - 11 X - 12 r + 24,

which is positive for `r >= 5`, `X >= 25`. For `r = 3`: if `c = 3` then `n = 15` and
`phi(27) = 18` is not `phi(15) + 12`; if `c >= 4` then 3 divides `n` exactly once, so
`9 sigma(n) phi(n) <= 8 n^2`, which is `X^2 - 15 X + 22 <= 0` and fails for `X >= 27`.
This is the lemma pair `no_shift_prime_power`, `no_shift_three_power` of the two accepted
reductions of the H4 steps.

A and B settle T' whenever `omega(n) = 1` or `omega(m) = 1`.

## 3. Two primes on both sides: setup

From here on

    n = p^a q^b,  p < q;      m = n + 12 = r^c s^d,  r < s;      a + b >= 3,  c + d >= 3,

all four primes odd. Put `U = p^(a-1) q^(b-1)` and `V = r^(c-1) s^(d-1)`. By (1.1), (1.2):

    U (p + q - 1) = V (r + s - 1)                                               (3.1)
    U p q + 12 = V r s                                                          (3.2)
    E(n) = E(m)                                                                 (3.3)

A prime dividing both `n` and `m` divides 12, so it is 3. Hence either 3 divides both (then
`p = r = 3`, section 4) or the four primes are distinct and at least 5 (section 5).

## 4. The shared prime 3

`n = 3^a q^b`, `m = 3^c s^d`, `q, s >= 5`. Now (3.1) is `U (q+2) = V (s+2)` and (3.2) is
`U q + 4 = V s`. Subtracting (identity N1):

    V = U - 2.                                                                  (4.1)

9 cannot divide both `n` and `m`, so `a = 1` or `c = 1`.

* `a = 1`. Then `b >= 2`, `U = q^(b-1)`, and (3.2) gives
  `s = (q^b + 4)/(q^(b-1) - 2) = q + (2q + 4)/(q^(b-1) - 2)`.
  For `b >= 3` the fraction lies strictly between 0 and 1. For `b = 2` it is `2 + 8/(q-2)`,
  and `q - 2` is odd and at least 3, so it does not divide 8. No solution.
* `a >= 2`, so `c = 1`, `d >= 2`, `V = s^(d-1)`, `U = V + 2`, and
  `q = (s^d - 4)/(s^(d-1) + 2) = s - (2s + 4)/(s^(d-1) + 2)`.
  For `d >= 3` the fraction lies strictly between 0 and 1. For `d = 2` it equals 2, so
  `q = s - 2`, `U = q + 4`. Since `U = 3^(a-1) q^(b-1)` and `q` does not divide 4, `b = 1` and

      n = 3^a q,   m = 3 (q+2)^2,   3^(a-1) = q + 4.                            (4.2)

  This family satisfies the phi condition whenever `q` and `q + 2` are prime (`a = 3`:
  135 and 147; `a = 6`: 174231 and 174243; these are the only pairs with the phi condition that
  the search of section 8 finds). The sigma condition fails: with `2 sigma(3^a) = 9q + 35`
  and `sigma(m) = 4 (q^2 + 5q + 7)` (identity N2)

      2 (sigma(m) - sigma(n) - 12) = -(q^2 + 4q + 3) < 0.

## 5. Four distinct primes

Now `p, q, r, s >= 5` are distinct, so `gcd(U, V) = 1`, and (3.1) gives a positive integer `k`
with

    p + q - 1 = V k,        r + s - 1 = U k.                                    (5.1)

`k` is odd, because `p + q - 1` is odd. The four shapes are distinguished by which of `b`, `d`
is 1. When `b = 1` we have `a >= 2`, and when `d = 1` we have `c >= 2`.

### 5.1 Shape (i): `b >= 2` and `d >= 2`. Uses (5.1) only

Write `U = q U1`, `V = s V1` with `U1 = p^(a-1) q^(b-2)`, `V1 = r^(c-1) s^(d-2)`. Multiplying
the two equations of (5.1) and using `p + q - 1 < 2q`, `r + s - 1 < 2s`:

    q s U1 V1 k^2 < 4 q s.

`U1` and `V1` are 1 or at least 5, so `U1 = V1 = k = 1`. Then `p + q - 1 = s` and
`r + s - 1 = q`, so `p + r = 2`. Impossible.

### 5.2 Shape (ii): `b >= 2`, `d = 1`, `c >= 2`. So `m = r^c s`, `V = w := r^(c-1)`

**`a = 1`** (`n = p q^b`). Uses (5.1) and (3.3) only. Put `v = q^(b-1) = U`, `v' = sigma(q^(b-2))`,
`w' = sigma(r^(c-2))`. By (1.4), `E(n) = 2v + (p+1) v'` and `E(m) = 2w + (s+1) w'`. With
`s = v k - r + 1` and `(r-1) w' = w - 1` (identity S-ii-3):

    E(m) = (v k + 1) w' + w + 1.

Since `(q-1) v' = v - 1` and `p + 1 <= q - 1`, we have `(p+1) v' < v`, so `E(n) < 3v`, while
`E(m) > v k`. Hence `k < 3`, and `k = 1` because `k` is odd. Then `(v+1) w' < 3v` forces
`w' <= 2`, so `w' = 1` (`w'` is 1 or at least `r + 1`), `w = r`, and (5.1) reads
`r = p + q - 1`. Now (3.3) is `r + 2 = v + (p+1) v'`, that is `p + q + 1 = v + (p+1) v'
>= v + p + 1`, so `v <= q`. Then `s = v - r + 1 <= 2 - p < 0`. Impossible.

(The parity of `k` is needed: without it the integer system has solutions, for example
`(p, q, r, s, v, v', w, w', k) = (9, 28, 18, 93, 55, 2, 18, 1, 2)`.)

**`a >= 2`** (so `a, b >= 2`). Uses (5.1), (3.2). Write `U = p q T`, `T = p^(a-2) q^(b-2)`;
`T = 1` or `T >= p`. Substituting `s = U k - r + 1` into (3.2) (identities S-ii-1, S-ii-2):

    U W = r w (r-1) + 12,      W := r (p + q - 1) - p q = r (r-1) - (p-r)(q-r).     (5.2)

So `W >= 1`. Three positions of `r`:

* `r < p < q`. Then `(p-r-2)(q-r-2) >= 0` gives `(p-r)(q-r) >= 2 (p+q-2r) - 4
  = 2 w k - 4r - 2`, and `W >= 1` gives `(p-r)(q-r) <= r(r-1) - 1`. So
  `2 w k <= r^2 + 3r + 1`, which excludes `w >= r^2`. Hence `w = r` (`c = 2`) and
  `U <= U W = r^3 - r^2 + 12 < r^3`. If `T >= p` then `U >= p^2 q > r^3`. So `T = 1`.
* `p < r < q`. Then `W > r (r-1)`, so `U r (r-1) < r w (r-1) + 12`, and `U <= w`. But
  `w <= w k = p + q - 1 < p q <= U`. Impossible.
* `p < q < r`. Then `w k = p + q - 1 < 2r <= 2w`, so `k = 1` and `w = r = p + q - 1`. Then
  `W = r^2 - p q > r^2 / 2` (because `4 p q <= (r+1)^2 < 2 r^2`), `U >= p q >= 5q` and
  `2q > r`, so `U W > (5/4) r^3 > r^3 - r^2 + 12`. Impossible.

So `T = 1`: `a = b = 2`, `n = (p q)^2` is a perfect square, while `m = r^2 s` is not.
Excluded by section 5.5.

### 5.3 Shape (iii): `b = 1`, `a >= 2`, `d >= 2`. So `n = p^a q`, `U = u := p^(a-1)`

This is shape (ii) with the two sides exchanged. Only the sign of 12 changes, and the proofs
above tolerate it.

**`c = 1`** (`m = r s^d`). The argument of 5.2, `a = 1`, with `(p, q, v, v')` replaced by
`(r, s, s^(d-1), sigma(s^(d-2)))` and `(r, s, w, w')` by `(p, q, u, sigma(p^(a-2)))`. It does not
use (3.2), so nothing changes.

**`c >= 2`**. Write `V = r s T`, `T = r^(c-2) s^(d-2)`. Substituting `q = V k - p + 1` into (3.2):

    V W' = p u (p-1) - 12,     W' := p (r + s - 1) - r s = p (p-1) - (r-p)(s-p).

The three positions of `p` relative to `r < s` are treated as in 5.2 (the bounds
`V <= V W' < p^3` and `V p (p-1) < p u (p-1)` are even easier with `-12`). Conclusion: `T = 1`,
`m = (r s)^2` is a perfect square while `n = p^2 q` is not. Excluded by section 5.5.

### 5.4 Shape (iv): `b = d = 1`, `a, c >= 2`. So `n = p^a q`, `m = r^c s`

Put `u = p^(a-1)`, `w = r^(c-1)`; by (5.1) `q = w k - p + 1`, `s = u k - r + 1`. Then (3.2)
becomes (identity S-iv-1)

    u w k (p - r) = (p-1) p u - (r-1) r w - 12,                                 (5.3)

and (3.3), with `E(n) = 2u + (q+1) u'`, `E(m) = 2w + (s+1) w'`, becomes, after using (5.3)
(identity S-iv-2),

    k ((p-1) u - (r-1) w) = (p - r)(p u + r w - 1) - 12.                        (5.4)

**`p > r`.** Put `dl = p - r >= 2`.

* (5.3) gives `w k dl < p (p-1)`. Since `q > p`, `w k = p + q - 1 >= 2p + 1`, hence
  `2 dl <= p - 2`, that is `dl <= r - 2`.
* `c = 2`: if `w >= r^2` then `w k dl >= r^2 dl >= (r + dl)(r + dl - 1) = p (p-1)` for
  `2 <= dl <= r - 2`, `r >= 5`. Contradiction. So `w = r`.
* `a <= 3`: (5.3) is `u (p (p-1) - w k dl) = (r-1) r w + 12`, and the bracket is a positive
  integer, so `u <= r^3 - r^2 + 12 < p^3`. So `u = p` or `u = p^2`.
* `u = p`, `w = r` (`n = p^2 q`, `m = r^2 s`): subtracting (5.4) from (5.3) leaves
  (identity S-iv-3) `(k - 1)(p - r)(p - 1)(r - 1) = 0`. So `k = 1` and
  `q = r - p + 1 <= 0`. Impossible.
* `u = p^2`, `w = r` (`n = p^3 q`, `m = r^2 s`): (5.4) is (identity S-iv-4)

      (k - dl) Den = Num,   Den = (p-1) p^2 - (r-1) r,   Num = dl (2 r^2 + p^2 - r - 1) - 12,

  and `Num > 0`, `Den - Num = r (r-1)^2 + (r-1) dl (dl-1) + 12 > 0` (identity S-iv-5).
  So `0 < k - dl < 1`. Impossible.

**`p < r`.** The mirror image, with `dl = r - p`: (5.3) gives `u k dl < r (r-1)`; `s > r`
gives `dl <= p - 2`; then `u = p` (`a = 2`); `w <= p^3 - p^2 - 12 < r^3`, so `w = r` or
`w = r^2`. For `w = r` identity S-iv-3 gives `k = 1` and `s = p - r + 1 <= 0`. For `w = r^2`
(`n = p^2 q`, `m = r^3 s`) (5.4) is `(k - dl) Den' = Num'` with
`Den' = (r-1) r^2 - (p-1) p`, `Num' = dl (2 p^2 + r^2 - p - 1) + 12 > 0` and
`Den' - Num' = p (p-1)^2 + (p-1) dl (dl-1) - 12 > 0` (identities S-iv-6, S-iv-7).

### 5.5 Squares

`sigma(N)` is odd exactly when `N` is a square or twice a square. For odd `N` that means: when
`N` is a square. Since `sigma(m) = sigma(n) + 12`, `n` is a square if and only if `m` is. In 5.2
and 5.3 exactly one of the two is a square. (In the step R1.H1.R1.H3 the same fact is available
directly: both `n` and `n + 12` are assumed to have a prime with odd exponent.)

This completes the proof of T'.

## 6. Which equation is used where

| Case | `m - n = 12` (3.2) | cototient (3.1) | `E` (3.3) | other |
|---|---|---|---|---|
| A, `n = p^a` | yes | yes | yes (through `Delta`) | (F) for `m`; `p` odd |
| B, `m = r^c` | yes | yes | yes (through `Delta`) | (F) for `n` |
| 4, shared 3 | yes | yes | sigma on the family (4.2) | 9 does not divide both |
| 5.1 (i) | no | yes | no | |
| 5.2 (ii), `a = 1` | no | yes | yes | `k` odd |
| 5.2 (ii), `a >= 2` | yes | yes | no | not both squares |
| 5.3 (iii) | as (ii) | | | |
| 5.4 (iv) | yes | yes | yes | |

## 7. The case lemmas as statements about integers

These are the forms tested in `scripts/tprime_cases.py` and intended for the Lean file. No
primality is assumed.

* **S-i.** `p < q`, `r < s`, `p >= 2`, `U1, V1, k >= 1`, each of `U1`, `V1` equal to 1 or at
  least 4, `p + q - 1 = s V1 k`, `r + s - 1 = q U1 k`. Impossible.
* **E1.** `p >= 2`, `q >= p + 2`, `r >= 2`, `s >= 1`, `v', w' >= 1`, `w' = 1` or `w' >= 3`,
  `k >= 1` odd, `(q-1) v' = v - 1`, `(r-1) w' = w - 1`, `p + q - 1 = w k`, `r + s - 1 = v k`,
  `2v + (p+1) v' = 2w + (s+1) w'`. Impossible.
* **SQ.** `p, q, r` odd, `5 <= p < q`, `r >= 5`, `r` different from `p` and `q`, `w = r` or
  `w >= r^2`, `k >= 1`, `p + q - 1 = w k`, `T = 1` or `T >= p`, `t = 12` or `t = -12`,
  `p q T (r (p+q-1) - p q) = r w (r-1) + t`. Then `T = 1`, `r < p`, `w = r`.
* **S-iv.** `p, r` odd, at least 5, different; `u` a power `p^i`, `w` a power `r^j`,
  `i, j >= 1`; `k >= 1`; `q = w k - p + 1 > p`; `s = u k - r + 1 > r`; (5.3) and (5.4).
  Impossible.
* **N.** `q, s >= 5`, `U (q+2) = V (s+2)`, `U q + 4 = V s`, `U = 3^(a-1) q^(b-1)`,
  `V = 3^(c-1) s^(d-1)`, `a + b >= 3`, `c + d >= 3`, `a = 1` or `c = 1`. Then (4.2).
* **A.** `p` odd, `p >= 17`, `X >= p^2`, `Y >= 1`: (2.1) has no solution. (In Lean: `p >= 3`
  odd, `p != 15`, `Y >= 2`; the cases `p <= 13` are part of the lemma.)

## 8. Search results

`scripts/tprime_search.c` runs over all odd `n` in a range, keeps the pairs `(n, n + 12)` with
at most two distinct primes and at least three prime factors on each side, and prints those
with `phi(n+12) = phi(n) + 12`.

Run of 2026-12-01, all odd `n` below `10^11` (four processes, about 20 minutes each):

    range [3, 10^11): 8158978 pairs with both shapes
                      phi condition:   2 pairs   (135, 147) and (174231, 174243)
                      sigma condition: 0 pairs
                      both:            0 pairs

The two pairs with the phi condition are the members `a = 3` and `a = 6` of the family (4.2):
`135 = 3^3 * 5`, `147 = 3 * 7^2`, and `174231 = 3^6 * 239`, `174243 = 3 * 241^2`. So below
`10^11` the phi condition alone already excludes every pair with four distinct primes; the proof
in section 5 does not rely on that.

`scripts/tprime_cases.py` (bound 60) examines the case lemmas of section 7 on boxes of integers
and finds no counterexample. Two things it shows besides:

* Lemma E1 needs "`k` odd" (it prints an integer solution with `k = 2`), and lemma A needs
  "`p` odd".
* The equations of SQ and of S-iv have no integer solutions at all in the boxes searched (for
  S-iv not even (5.3) alone, for odd `p, r < 400`), so there the lemmas hold vacuously. The
  script therefore also tests each inequality of their proofs separately, on every point of a
  box (the lines `SQ-alpha-1` to `S-iv-f` of its output).

## 9. What this gives for the tree

Step R1.H1.R1.H3 is: odd `n`, `A n`, `omega(n) <= 2`, `Omega(n) >= 3`, `Omega(n+12) >= 3`, a
prime of odd exponent on each side. By case A and T', what remains of it is exactly

    n = p^a q^b  (two primes, a + b >= 3)   and   omega(n + 12) >= 3,

the mirror image of the two-prime branch of step R1.H1.R1.H4. In that remaining case
`8` divides `phi(n + 12)`, so `phi(n) = 4 mod 8` and `p = q = 3 mod 4`. The reduction
`OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` proves everything else (case A,
case B, sections 4 and 5, in that order of the file: `no_prime_power_left`,
`no_shift_prime_power` / `no_shift_three_power`, `three_case`, `coprime_case`, assembled in
`two_vs_two` and `main`) and leaves this case as three hypotheses split by the shape of `n`:
`p q^b`, `p^a q`, and both exponents at least two. `tools/check.sh` accepted it on 2026-12-01.

Step R2.H1.R1.H3 is the same statement with at least four prime factors on each side and five
on one. T' applies to it unchanged, and
`OeisA56777.comesFromPrimeQuadruple_of_a.R2.H1.R1.H3.R1.lean` is the corresponding reduction
(same lemmas, accepted on 2026-12-01).
