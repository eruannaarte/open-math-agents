# A056777: two lenses, the H4 reductions, and the two-primes-versus-two-primes target

Written 2026-12-01 (model claude-fable-5-2). Upstream main then: e19e907c0b.
Source of the conjecture: Choudhury and Wei, arXiv:2606.10331, Conjecture 1.1 (their Theorem 2.2
covers squarefree semiprime pairs). The R1 reduction proves the converse whenever both endpoints
are squarefree.

## 1. The reformulation ("two lenses")

For a number N put

    c(N) = N - phi(N)      (cototient)
    s(N) = sigma(N) - N    (aliquot sum)

`A n` says: n composite, c(n+12) = c(n) and s(n+12) = s(n). So n and m = n + 12 are two numbers
that look identical through both lenses. Write c, s for the shared values and E = s - c
(= sigma + phi - 2N, the same for both). Then for N = n and N = m

    sigma(N) * phi(N) = (N + s)(N - c) = N^2 + E*N - s*c
    Delta(N) := N^2 - sigma(N)*phi(N) = s*c - E*N        (linear in N, shared coefficients)

so Delta(n) - Delta(m) = 12*E. On the other hand
Delta(N)/N^2 = 1 - prod over prime powers l^k || N of (1 - l^-(k+1)), which is a statement about
the factorization. This is what made the prime-power endpoint steps fall: one side's Delta is
known exactly, the other side's is bounded below by its factorization.

Second fact: c(N) = (N / rad N) * c(rad N). So the repeated part N / rad(N) divides c. When n and m
are coprime (they are odd, so gcd divides 3), (n / rad n) divides (m / rad m) * c(rad m), hence
divides c(rad m).

For a semiprime N = x*y: c = x + y - 1, s = x + y + 1, E = 2. A prime quadruple gives
p + (p+8) = (p+2) + (p+6), which is why both lenses agree there.

## 2. Open steps of the tree with no pull request from anyone (2026-12-01)

R1.H1.R1.H2/H3/H4, R2.H1.R1.H2/H3/H4, R1.H2.R1.H2/H4, R2.H2.R2.H2/H3. Each contains an
unbounded family "two distinct primes on one side, three or more on the other".

## 3. H4 reductions (prime-power branch)

Draft: wip/a56777/OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H4.R1.lean
(lint ok on 2026-12-01; NOT yet compiled). It proves the branch n + 12 = p^e:

* p >= 5: (p-1)(sigma(n) phi(n) + n - n^2) = X p^2 - 2 X p - 11 X - 12 p + 24 > 0 with
  X = p^(e-1), so n has at most one prime (same lemma as the filed R1.H2.R1.H3 proof).
* p = 3: 3 divides n exactly once, so 9 sigma phi <= 8 n^2, i.e. X^2 - 15 X + 22 <= 0, false for
  X >= 27; e = 3 is n = 15, where phi(27) = 18 is not phi(15) + 12.

and leaves the two-prime branch as H1 (p * q^b), H2 (p^a * q), H3 (p^a * q^b, a, b >= 2).
The twin for R2.H1.R1.H4 (e >= 5, a + b >= 4, slightly different assumption list) is to be cloned
from it once it compiles.

Also on paper: in R1.H1.R1.H3 the case n = p^a is impossible. Delta(m) = p^(a-1) -
12 (p^(a-1) - 1)/(p-1) < m forces m = l^k, and then l^(k-1) (p-1) = p^(a-1) (p-13) + 12 with
l = p + 12 + t gives p^(a-1) (156 - t (p-13)) = 156 + 12 t. For p <= 13 the left side of the
first equation is not a positive power; for p >= 17 the size bound p^2 <= 156 + 12 t with
t < 156/(p-13) leaves p in {17, 19} and a = 3, and neither gives an integer t.

## 4. Harder target T': at most two primes on both sides

(Later the same day: T' is proved. The complete argument is in `T_PRIME.md`, and the Lean
reduction `OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.lean` contains it. The "TO DO"
list below is kept as it was written.)

Claim to prove: there is no odd n with A n, omega(n) <= 2, omega(n+12) <= 2, at least three
prime factors with multiplicity on each side. It would cut R1.H1.R1.H3 down to "n = p^a q^b
against three or more primes", the same kind of residue as the H4 two-prime branch.

Prime-power cases on either side are section 3. Left: n = p^a q^b, m = r^c s^d with p < q,
r < s. Put U = p^(a-1) q^(b-1), V = r^(c-1) s^(d-1); both are at least 3.

Coprime case. c(n) = U (p+q-1) and c(m) = V (r+s-1) are equal and gcd(U, V) = 1, so

    p + q - 1 = V k,    r + s - 1 = U k,    k odd, k >= 1.            (1)
    U p q + 12 = V r s                                                  (2)

DONE on paper, case b >= 2 and d >= 2 (the larger prime is repeated on both sides), using (1)
only. U >= q and V >= s give s > q k / 2 and q > s k / 2, so k = 1. Then U < 2 s and V < 2 q.
b >= 3 would give q^2 < 2 s <= 2 V < 4 q, impossible; so b = 2 and likewise d = 2. Then
p^(a-1) r^(c-1) < 4, which leaves three patterns:
  * a = 1, c = 1:        q = r + s - 1 and s = p + q - 1 give p + r = 2.
  * p = 3, a = 2, c = 1: s = q + 2 and 3 q = r + s - 1 give r = 2 q - 1 > s.
  * r = 3, c = 2, a = 1: q = s + 2 and 3 s = p + q - 1 give p = 2 s - 1 > q.
All impossible.

TO DO:
  * b >= 2, d = 1 (so c >= 2): s = U k - r + 1, and (2) becomes
        U * (r (r-1) - (p-r)(q-r)) = r^c (r-1) + 12.                    (*)
    With q > r^(c-1)/2 this bounds everything by powers of r; expect c <= 3 and a finite
    analysis like the r^4*s and r^3*s^2 shapes of #142820.
  * b = 1, d >= 2 (so a >= 2): the mirror image, with -12.
  * b = 1 and d = 1 (a >= 2, c >= 2): n = p^a q, m = r^c s. Probably needs the sigma equation.
  * the shared prime 3 (p = r = 3): U and V are no longer coprime.
  * even n is a different step (H1, H2 of the same reductions).

## 5. What stays hard

Two primes against three or more. First moments (sum of 1/prime) and the deficits Delta/N^2 of
the two sides can be matched by real numbers in every shape tried, so only integrality can
exclude them. Useful constraint found: with m = p^a q^b and n = W^2 * o (o the product of the
one or two odd-exponent primes), W divides p + q - 1 when 3 does not divide n. Every prime of n
exceeds (n/m) p q/(p+q).
