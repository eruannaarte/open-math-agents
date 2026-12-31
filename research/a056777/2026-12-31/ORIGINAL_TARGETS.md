# A056777 original declarations

These are source excerpts for comparison. The complete imported modules remain authoritative. The parent reduction credits @galkatz373. Its [submission](https://github.com/lefttosolve2/open-math-agents/pull/118303) and the [pinned formal-conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/56777.lean) are separate.

## OeisA56777.A

From the Formal Conjectures Authors, 2026, under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).

```lean
def A (n : ℕ) : Prop :=
  ¬n.Prime ∧ 1 < n ∧ totient (n + 12) = totient n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12
```

## Original H2 and H4

In `OMAReductions/R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.lean`, namespace `OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1`, lines 745–752 and 764–769.

```lean
def H2 : Prop :=
  ∀ u r s j d : ℕ, Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    False

def H4 : Prop :=
  ∀ n r s j d : ℕ, Odd n → A n →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → n + 12 = r ^ (2 * j) * s ^ d →
    3 ≤ (n.primeFactors.filter fun q => Odd (n.factorization q)).card →
    False
```

The definitions named H2 inside individual partial submissions can refer to smaller obligations. Check the fully qualified target before declaring success.
