import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
import Mathlib

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H2.R2 of step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H2
-- Credit: @eruannaarte

/- The square times a prime forces exactly two squared primes and a
squarefree cofactor, with the base of the upper square above 10000.
The other two steps separate the higher even powers with a simple
partner from the case where both upper primes repeat. -/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R2

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace MixedJump

/-- When an integer is 2 modulo 3 its complementary divisors have opposite
residues. Sum the congruences over all divisors. -/
theorem sigma_mod_three {n : ℕ} (hn : n % 3 = 2) : σ 1 n % 3 = 0 := by
  have hs : 3 ∣ ∑ d ∈ n.divisors, (d + n/d) := by
    apply Finset.dvd_sum
    intro d hd
    have h : d * (n / d) % 3 = 2 := by rw [Nat.mul_div_cancel' (mem_divisors.mp hd).1, hn]
    rw [Nat.mul_mod] at h
    have hx := Nat.mod_lt d (by decide : 0 < 3)
    have hy := Nat.mod_lt (n/d) (by decide : 0 < 3)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    interval_cases h1 : d % 3 <;> interval_cases h2 : (n / d) % 3 <;> simp_all
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors n (fun x => x)] at hs
  rw [sigma_one_apply]
  omega

/-- The unequal divisor-sum jump of H2 rules out one residue class entirely. -/
theorem half_mod_three {n : ℕ} (jump : σ 1 (n+6) = σ 1 n + 4) : n % 3 ≠ 2 := by
  intro bad
  have := sigma_mod_three bad
  have := sigma_mod_three (show (n+6)%3 = 2 by omega)
  omega

/-- A single elimination identity valid on both branches. -/
theorem transfer {x h r s a d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (ha : 0 < a) (hd : 0 < d) (shape : x+h = r^a*s^d)
    (jump : (x+h).totient = x.totient + 12) :
    r*s * (x.totient + 12) = (x+h) * ((r-1)*(s-1)) := by
  rw [← jump, shape, Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left a |>.pow_right d),
    Nat.totient_prime_pow hr ha, Nat.totient_prime_pow hs hd]
  have ar : r^(a-1)*r = r^a := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have ds : s^(d-1)*s = s^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  calc
    _ = r^(a-1)*r * (s^(d-1)*s) * ((r-1)*(s-1)) := by ring
    _ = _ := by rw [ar, ds]

/-- The repeated part and every common divisor of the input and its totient
are bounded by a quantity independent of both exponents. -/
theorem common_dvd {x h r s a d c : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (ha : 0 < a) (hd : 0 < d) (shape : x+h = r^a*s^d)
    (jump : (x+h).totient = x.totient + 12) (hx : c ∣ x) (hφ : c ∣ x.totient) :
    c ∣ 12*r*s - h*((r-1)*(s-1)) := by
  have t := transfer hr hs hrs ha hd shape jump
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hφ
  refine ⟨i*((r-1)*(s-1)) - r*s*j, ?_⟩
  rw [hj,hi] at t
  rw [Nat.mul_sub c]
  have bal : 12*r*s + c*(r*s*j) = c*(i*((r-1)*(s-1))) + h*((r-1)*(s-1)) := by
    calc
      _ = r*s*(c*j+12) := by ring
      _ = _ := t.trans (by ring)
  omega

/-- An exponent-free obstruction for both shifts. -/
theorem repeated_dvd {x h r s a d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (ha : 0 < a) (hd : 0 < d) (shape : x+h = r^a*s^d)
    (jump : (x+h).totient = x.totient + 12) :
    x / (∏ p ∈ x.primeFactors, p) ∣ 12*r*s - h*((r-1)*(s-1)) := by
  apply common_dvd hr hs hrs ha hd shape jump
  · exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd x)
  · rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _

/-- A common factor divides a much smaller number on the full shift. -/
theorem full_dvd {n r s j d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (hj : 1 ≤ j) (hd : d%4 = 1) (shape : n+12 = r^(2*j)*s^d)
    (jump : (n+12).totient = n.totient + 12) :
    n / (∏ p ∈ n.primeFactors, p) ∣ 12*(r+s-1) := by
  have h := repeated_dvd hr hs hrs (by omega : 0 < 2*j) (by omega : 0 < d) shape jump
  have e : 12*r*s - 12*((r-1)*(s-1)) = 12*(r+s-1) := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
    rw [hi,hk]
    simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rwa [e] at h

/-- For H2 the controlling integer has one extra product term. -/
theorem half_dvd {n r s j d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (hj : 1 ≤ j) (hd : d%4 = 1) (shape : n+6 = r^(2*j)*s^d)
    (jump : (n+6).totient = n.totient + 12) :
    n / (∏ p ∈ n.primeFactors, p) ∣ 6*(r*s+r+s-1) := by
  have h := repeated_dvd hr hs hrs (by omega : 0 < 2*j) (by omega : 0 < d) shape jump
  have e : 12*r*s - 6*((r-1)*(s-1)) = 6*(r*s+r+s-1) := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
    rw [hi,hk]
    simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rwa [e] at h

/-- For H2, s cannot be 2 modulo 3 unless r is 3. -/
theorem half_residue {x r s j d : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (hd : d%4=1) (shape : x+6=r^(2*j)*s^d) (jump : σ 1 (x+6) = σ 1 x + 4) :
    s%3 ≠ 2 := by
  intro bad
  have hr0 : ¬ 3 ∣ r := fun dvd => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp dvd).symm
  have hr2 : r^2 ≡ 1 [MOD 3] := by
    rw [Nat.dvd_iff_mod_eq_zero] at hr0
    change r^2%3 = 1%3
    rw [Nat.pow_mod]
    have := Nat.mod_lt r (by decide : 0 < 3)
    interval_cases h : r%3 <;> simp_all
  have hs2 : s^2 ≡ 1 [MOD 3] := by
    change s^2%3 = 1%3
    rw [Nat.pow_mod, bad]
  have hs1 : s ≡ 2 [MOD 3] := bad
  obtain ⟨i,e⟩ : ∃ i, d=2*i+1 := ⟨d/2, by omega⟩
  rw [e, pow_succ, pow_mul, pow_mul s] at shape
  have ht := (hr2.pow j).mul ((hs2.pow i).mul hs1)
  simp only [one_pow,one_mul,← shape] at ht
  change (x+6)%3 = 2%3 at ht
  exact half_mod_three jump (by omega)

end MixedJump

/-
# The squarefree triple against a square times a prime
The same pair of elementary inequalities suffices for both shifts.
Related work on the full shift: Yi Yu, Zenodo 24770888, Theorem 1.
-/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace MixedTriple

theorem bounds (a b c : ℤ) : 3*(a*b+a*c+b*c) ≤ (a+b+c)^2 ∧
    3*(a+b+c)*(a*b*c) ≤ (a*b+a*c+b*c)^2 := by
  constructor
  · linarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  · linarith [sq_nonneg (a*b-a*c), sq_nonneg (a*b-b*c), sq_nonneg (a*c-b*c)]

set_option maxHeartbeats 1500000 in
private theorem impossible (r s A B C : ℤ) (hr : 5 ≤ r) (hs : 3 ≤ s)
    (hA : 3*B ≤ A^2) (hB : 3*A*C ≤ B^2)
    (sys : (2*A = 2*r+s-3 ∧ 2*B = 2*r^2+2*r*s+s+7 ∧ C = r^2*s-6) ∨
           (2*A = 2*r+s+1 ∧ 2*B = 2*r^2+2*r*s+s-1 ∧ C = r^2*s-12)) : False := by
  have low : 5*r < s := by
    by_contra! h
    have hc : 6*(2*r^2+2*r*s+s-1) ≤ (2*r+s+1)^2 := by
      have ha : 0 ≤ 2*A ∧ 2*A ≤ 2*r+s+1 ∧ 2*r^2+2*r*s+s-1 ≤ 2*B := by
        rcases sys with h|h <;> omega
      linarith [pow_le_pow_left₀ ha.1 ha.2.1 2, ha.2.2]
    nlinarith [mul_nonneg (show 0 ≤ 5*r-s by omega) (show 0 ≤ s by omega)]
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r = u+5 := ⟨r-5, by omega, by omega⟩
  obtain ⟨v,hv,ev⟩ : ∃ v : ℤ, 0 ≤ v ∧ s = v+5*r := ⟨s-5*r, by omega, by omega⟩
  have hb : 6*(2*r+s-3)*(r^2*s-12) ≤ (2*r^2+2*r*s+s+7)^2 := by
    have h₀ : 0 ≤ 2*r+s-3 := by omega
    have h₁ : 0 ≤ r^2*s-12 := by
      nlinarith [show 25 ≤ r^2 by nlinarith, mul_nonneg (sq_nonneg r) (show 0 ≤ s-3 by omega)]
    have h₂ : 0 ≤ 2*r^2+2*r*s+s-1 := by nlinarith
    have hx : 2*r+s-3 ≤ 2*A ∧ r^2*s-12 ≤ C ∧ 0 ≤ 2*B ∧ 2*B ≤ 2*r^2+2*r*s+s+7 := by
      rcases sys with h|h <;> omega
    linarith only [mul_le_mul hx.1 hx.2.1 h₁ (by omega : 0 ≤ 2*A),
      pow_le_pow_left₀ hx.2.2.1 hx.2.2.2 2, hB]
  have hpos : 0 < 66*u^4 + 24*u^3*v + 1110*u^3 + 2*u^2*v^2 + 298*u^2*v +
      6557*u^2 + 16*u*v^2 + 1142*u*v + 14746*u + 29*v^2 + 1174*v + 7472 := by positivity
  rw [ev,eu] at hb
  linarith only [hpos,hb]

private theorem prime_sum {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using sigma_one_apply_prime_pow (i := 1) hp

private theorem formulas {a b c r s : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    (a*b*c).totient = (a-1)*(b-1)*(c-1) ∧
    σ 1 (a*b*c) = (a+1)*(b+1)*(c+1) ∧
    (r^2*s).totient = r*(r-1)*(s-1) ∧
    σ 1 (r^2*s) = (r^2+r+1)*(s+1) := by
  have u := (Nat.coprime_primes ha hb).mpr hab
  have v := Nat.Coprime.mul_left ((Nat.coprime_primes ha hc).mpr hac)
    ((Nat.coprime_primes hb hc).mpr hbc)
  have w := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 2
  have sq : σ 1 (r^2) = r^2+r+1 := by
    rw [sigma_one_apply_prime_pow hr]
    simp [Finset.sum_range_succ]
    ring
  rw [Nat.totient_mul v, Nat.totient_mul u, Nat.totient_prime ha,
    Nat.totient_prime hb, Nat.totient_prime hc, isMultiplicative_sigma.map_mul_of_coprime v,
    isMultiplicative_sigma.map_mul_of_coprime u, prime_sum ha, prime_sum hb, prime_sum hc,
    Nat.totient_mul w, Nat.totient_prime_pow hr (by decide : 0 < 2), Nat.totient_prime hs,
    isMultiplicative_sigma.map_mul_of_coprime w, prime_sum hs, sq]
  norm_num

/-- Both jump systems are impossible for a squarefree triple paired with r²s.
Here the small prime r=3 is separated below. -/
theorem no_triple_large {a b c r s : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : 5 ≤ r) (ls : 3 ≤ s)
    (hφ : (r^2*s).totient = (a*b*c).totient + 12)
    (sh : (a*b*c+6 = r^2*s ∧ σ 1 (r^2*s) = σ 1 (a*b*c) + 4) ∨
          (a*b*c+12 = r^2*s ∧ σ 1 (r^2*s) = σ 1 (a*b*c) + 12)) : False := by
  obtain ⟨hf,hg,hi,hj⟩ := formulas ha hb hc hab hac hbc hr hs hrs
  rw [hf,hi] at hφ
  rw [hj,hg] at sh
  have h := bounds (a:ℤ) b c
  apply impossible (r:ℤ) s _ _ _ (by exact_mod_cast lr) (by exact_mod_cast ls) h.1 h.2
  have hw := congrArg (fun t : ℕ => (t:ℤ)) hφ
  push_cast [ha.one_lt.le,hb.one_lt.le,hc.one_lt.le,hr.one_lt.le,hs.one_lt.le] at hw
  rcases sh with ⟨he,hg⟩|⟨he,hg⟩
  · left
    zify at he hg
    refine ⟨?_,?_,?_⟩ <;> linarith only [he,hg,hw]
  · right
    zify at he hg
    refine ⟨?_,?_,?_⟩ <;> linarith only [he,hg,hw]

/-- For a squarefree triple divisible by 3, jumping up to 9s would make
the sum of the other two primes at most 8. -/
private theorem exclude_three_left {b c s : ℕ} (hb : b.Prime) (hc : c.Prime)
    (eb : 3 ≠ b) (ec : 3 ≠ c) (hbc : b ≠ c) (hs : s.Prime) (es : 3 ≠ s)
    (ob : Odd b) (oc : Odd c)
    (hφ : (3^2*s).totient = (3*b*c).totient + 12)
    (sh : 3*b*c+6 = 3^2*s ∨ 3*b*c+12 = 3^2*s) : False := by
  have hbl : 5 ≤ b := by have := hb.two_le; have := ob.not_two_dvd_nat; omega
  have hcl : 5 ≤ c := by have := hc.two_le; have := oc.not_two_dvd_nat; omega
  obtain ⟨hf,_,hi,_⟩ := formulas Nat.prime_three hb hc eb ec hbc Nat.prime_three hs es
  rw [hf, hi] at hφ
  zify [hb.one_lt.le, hc.one_lt.le, hs.one_lt.le] at hφ
  rcases sh with e|e <;> zify at e <;> linarith

/-- Elimination of the first possible exponent pair, for either shift. -/
theorem no_triple {a b c r s : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (odd : Odd (a*b*c))
    (hφ : (r^2*s).totient = (a*b*c).totient + 12)
    (sh : (a*b*c+6 = r^2*s ∧ σ 1 (r^2*s) = σ 1 (a*b*c) + 4) ∨
          (a*b*c+12 = r^2*s ∧ σ 1 (r^2*s) = σ 1 (a*b*c) + 12)) : False := by
  by_cases h : r = 3
  · subst r
    obtain ⟨e1,e2⟩ := Nat.odd_mul.mp odd
    obtain ⟨e3,e4⟩ := Nat.odd_mul.mp e1
    have gap : a*b*c+6 = 3^2*s ∨ a*b*c+12 = 3^2*s := sh.imp And.left And.left
    have dv : 3 ∣ a*b*c := by rcases gap with eq|eq <;> omega
    have h3 := Nat.prime_three
    rcases h3.dvd_mul.mp dv with p|p
    · rcases h3.dvd_mul.mp p with l|l
      · have he := (Nat.prime_dvd_prime_iff_eq h3 ha).mp l
        subst a
        exact exclude_three_left hb hc hab hac hbc hs hrs e4 e2 hφ gap
      · have he := (Nat.prime_dvd_prime_iff_eq h3 hb).mp l
        subst b
        rw [mul_comm a 3] at hφ gap
        exact exclude_three_left ha hc hab.symm hbc hac hs hrs e3 e2 hφ gap
    · have he := (Nat.prime_dvd_prime_iff_eq h3 hc).mp p
      subst c
      rw [show a*b*3 = 3*a*b by ring] at hφ gap
      exact exclude_three_left ha hb hac.symm hbc.symm hab hs hrs e3 e4 hφ gap
  · exact no_triple_large ha hb hc hab hac hbc hr hs hrs (by omega) (by omega) hφ sh

end MixedTriple

/-
# A common lower bound for the defect
The squarefree case of the inequality is used in Yi Yu, Theorem 1,
Zenodo 24770888, and in PR 268738 by para1lel. We use integral weights
to allow repeated factors as well.
-/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace MixedMoment
/-- `σ(ℓ^(b+1)) * (ℓ - 1) + 1 = ℓ^(b+2)` for a prime `ℓ`. -/
theorem sigma_prime_pow_geom {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ^(b+1)) * (ℓ - 1) + 1 = ℓ^(b+2) := by
  rw [sigma_one_apply_prime_pow hℓ]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := hℓ.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  exact geom_sum_mul_add m (b + 1 + 1)

/-- `σ(ℓ^(b+1)) φ(ℓ^(b+1)) + ℓ^b = ℓ^(2b+2)` for a prime `ℓ`. -/
theorem sigma_totient_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (b : ℕ) :
    σ 1 (ℓ^(b+1)) * (ℓ^(b+1)).totient + ℓ^b = ℓ^(2*b+2) := by
  have hg := sigma_prime_pow_geom hℓ b
  rw [Nat.totient_prime_pow hℓ (show 0 < b + 1 by omega), Nat.add_sub_cancel]
  calc σ 1 (ℓ^(b+1)) * (ℓ^b * (ℓ - 1)) + ℓ^b
      = ℓ^b * (σ 1 (ℓ^(b+1)) * (ℓ - 1) + 1) := by ring
    _ = ℓ^b * ℓ^(b+2) := by rw [hg]
    _ = ℓ^(2*b+2) := by ring

/-- Product defect of the mixed prime power, in terms of the two
repetition factors. -/
theorem defect {r s a b : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) :
    let m := r^(a+1)*s^(b+1)
    m^2 + r^a*s^b =
      σ 1 m * m.totient + r^a*s^b*(r^a*r^2+s^b*s^2) := by
  dsimp
  have hc := ((Nat.coprime_primes hr hs).mpr hrs).pow_left (a+1) |>.pow_right (b+1)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc]
  have u := sigma_totient_prime_pow hr a
  have v := sigma_totient_prime_pow hs b
  have w : (r^(a+1)*s^(b+1))^2 =
      (σ 1 (r^(a+1)) * (r^(a+1)).totient + r^a) *
      (σ 1 (s^(b+1)) * (s^(b+1)).totient + s^b) := by rw [u,v]; ring
  rw [w]
  have x : r^a*r^2*r^a = σ 1 (r^(a+1)) * (r^(a+1)).totient + r^a := by rw [u]; ring
  have y : s^b*s^2*s^b = σ 1 (s^(b+1)) * (s^(b+1)).totient + s^b := by rw [v]; ring
  rw [mul_add (r^a*s^b), show r^a*s^b*(r^a*r^2) = (r^a*r^2*r^a)*s^b by ring,
    show r^a*s^b*(s^b*s^2) = (s^b*s^2*s^b)*r^a by ring, x, y]
  ring

theorem weight_multiplicative_sum {a b : ℕ} (hab : a.Coprime b) :
    (∑ w ∈ (a*b).primeFactors, w^((a*b).factorization w - 1) : ℕ) = (∑ w ∈ (a).primeFactors, w^((a).factorization w - 1) : ℕ) + (∑ w ∈ (b).primeFactors, w^((b).factorization w - 1) : ℕ) := by
  rw [hab.primeFactors_mul, Finset.sum_union hab.disjoint_primeFactors,
    Nat.factorization_mul_of_coprime hab]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have h : ¬p ∣ b := fun hd => (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd : p ∣ 1)
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  · apply Finset.sum_congr rfl
    intro p hp
    have h : ¬p ∣ a := fun hd => (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hab.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp) : p ∣ 1)
    simp [Nat.factorization_eq_zero_of_not_dvd h]

/-- Weighted Cauchy in two terms, including a zero weight. -/
private theorem combine {a b u v f g : ℤ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (f0 : 0 ≤ f) (g0 : 0 ≤ g) (ha : u^2 ≤ a*f) (hb : v^2 ≤ b*g) :
    (u+v)^2 ≤ (a+b)*(f+g) := by
  have ht : 2*u*v ≤ a*g + b*f := by
    have h := mul_le_mul ha hb (sq_nonneg _) (mul_nonneg a0 f0)
    have hs : (2*u*v)^2 ≤ (a*g+b*f)^2 := by linarith only [h, sq_nonneg (a*g-b*f)]
    by_contra! hx
    nlinarith only [hs, mul_nonneg a0 g0, mul_nonneg b0 f0, hx]
  linarith

/-- The square of the cototient is at most the defect times the sum of
prime-power weights. This holds for all n, even with any number of squares. -/
theorem moment (n : ℕ) :
    0 ≤ (n:ℤ)^2 - (σ 1 n : ℤ) * n.totient ∧
    ((n:ℤ) - n.totient)^2 ≤ (∑ w ∈ (n).primeFactors, w^((n).factorization w - 1) : ℕ) * ((n:ℤ)^2 - (σ 1 n : ℤ) * n.totient) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
    have hw : (∑ w ∈ (p^(j+1)).primeFactors, w^((p^(j+1)).factorization w - 1) : ℕ) = p^j := by
      simp [Nat.primeFactors_prime_pow (by omega : j+1 ≠ 0) hp,
        Nat.Prime.factorization_pow hp]
    have hz := congrArg (fun k : ℕ => (k:ℤ)) (sigma_totient_prime_pow hp j)
    push_cast at hz
    have e : ((p:ℤ)^(j+1))^2 - (σ 1 (p^(j+1)) : ℤ) * (p^(j+1)).totient = p^j := by
      linear_combination -hz
    rw [hw]
    push_cast
    rw [e]
    constructor
    · positivity
    · rw [Nat.totient_prime_pow hp hk, Nat.add_sub_cancel]
      push_cast [hp.one_lt.le]
      apply le_of_eq
      ring
  | coprime a b ha hb hc ia ib =>
    have h₂ : 0 ≤ (a.totient:ℤ) * ((σ 1 a : ℤ) - a.totient) := by
      have : a.totient ≤ σ 1 a := by
        refine (Nat.totient_le a).trans ?_
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors.mpr ⟨dvd_refl a, by omega⟩)
      exact mul_nonneg (by positivity) (by omega)
    let X := ((a:ℤ)^2 - (σ 1 a : ℤ)*a.totient) * b^2
    let Y := ((b:ℤ)^2 - (σ 1 b : ℤ)*b.totient) * a.totient^2
    have hx : 0 ≤ X := mul_nonneg ia.1 (sq_nonneg _)
    have hy : 0 ≤ Y := mul_nonneg ib.1 (sq_nonneg _)
    have hu : (((a:ℤ)-a.totient)*b)^2 ≤ (∑ w ∈ (a).primeFactors, w^((a).factorization w - 1) : ℕ) * X := by
      dsimp [X]
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ia.2 (sq_nonneg _)
    have hv : (((b:ℤ)-b.totient)*a.totient)^2 ≤ (∑ w ∈ (b).primeFactors, w^((b).factorization w - 1) : ℕ) * Y := by
      dsimp [Y]
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ib.2 (sq_nonneg _)
    have hz := combine (by positivity : 0 ≤ ((∑ w ∈ (a).primeFactors, w^((a).factorization w - 1) : ℕ):ℤ)) (by positivity : 0 ≤ ((∑ w ∈ (b).primeFactors, w^((b).factorization w - 1) : ℕ):ℤ)) hx hy hu hv
    have hsum : X+Y ≤ ((a:ℤ)*b)^2 - ((σ 1 a:ℤ)*σ 1 b)*(a.totient*b.totient:ℤ) := by
      dsimp [X,Y]
      linarith only [mul_nonneg h₂ ib.1]
    rw [Nat.totient_mul hc, isMultiplicative_sigma.map_mul_of_coprime hc, weight_multiplicative_sum hc]
    push_cast at hz ⊢
    refine ⟨le_trans (add_nonneg hx hy) hsum, ?_⟩
    rw [show (a:ℤ)*b-a.totient*b.totient = ((a:ℤ)-a.totient)*b+((b:ℤ)-b.totient)*a.totient by ring]
    exact hz.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- For a squarefree integer this specializes to the number of distinct primes. -/
theorem squarefree_weight {n : ℕ} (h : Squarefree n) : (∑ w ∈ (n).primeFactors, w^((n).factorization w - 1) : ℕ) = n.primeFactors.card := by
  have hf : ∀ p ∈ n.primeFactors, p^(n.factorization p - 1) = 1 := by
    intro p hp
    have := h.natFactorization_le_one p
    rw [Nat.sub_eq_zero_of_le this, pow_zero]
  rw [Finset.sum_congr rfl hf]
  simp

end MixedMoment

namespace MixedMoment
set_option maxHeartbeats 1400000 in
/-- Given an upper bound on the shift in the defect, the integral
weights must be larger than the smaller of the two repetition factors.
A large repetition on either side suffices. -/
theorem force_weight (r s R S W T F : ℤ) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hw : 0 ≤ W)
    (hlarge : 81 ≤ R ∨ 81 ≤ S)
    (ht : R*S*(r+s-1) ≤ T)
    (hf : F ≤ R*S*(R*r^2+S*s^2-1+40*r*s))
    (hineq : T^2 ≤ W*F) :
    R < W ∨ S < W := by
  by_contra! hwle
  have r0 : 0 ≤ r := by omega
  have s0 : 0 ≤ s := by omega
  have R0 : 0 < R := by omega
  have S0 : 0 < S := by omega
  have g : 80*W ≤ R*S := by
    rcases hlarge with h|h
    · exact mul_le_mul (by omega) hwle.2 hw R0.le
    · rw [mul_comm R S]
      exact mul_le_mul (by omega) hwle.1 hw S0.le

  have z : 0 < R*S*(r+s-1)^2 - W*(R*r^2+S*s^2-1+40*r*s) := by
    have hcross : 0 < 3*r*s-4*r-4*s+2 := by nlinarith
    have q1 := mul_nonneg (sub_nonneg.mpr hwle.2) (by positivity : 0 ≤ R*r^2)
    have q2 := mul_nonneg (sub_nonneg.mpr hwle.1) (by positivity : 0 ≤ S*s^2)
    have q3 := mul_nonneg (sub_nonneg.mpr g) (by positivity : 0 ≤ r*s)
    have q4 := mul_pos (mul_pos R0 S0) hcross
    linarith only [q1,q2,q3,q4,hw]
  have t2 := pow_le_pow_left₀ (show 0 ≤ R*S*(r+s-1) from
    mul_nonneg (by positivity) (by omega)) ht 2
  linarith only [t2,hineq,mul_le_mul_of_nonneg_left hf hw,mul_pos (mul_pos R0 S0) z]

end MixedMoment

namespace MixedMoment
private theorem upper_sigma {r s a b : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≠ s) (lr : 3 ≤ r) (ls : 3 ≤ s) :
    4 * σ 1 (r^(a+1)*s^(b+1)) ≤ 9 * (r^(a+1)*s^(b+1)) := by
  have single : ∀ p k : ℕ, p.Prime → 3 ≤ p → 2 * σ 1 (p^(k+1)) ≤ 3*p^(k+1) := by
    intro p k hp h
    have aux := sigma_prime_pow_geom hp k
    rw [show k+2=k+1+1 by omega, pow_succ p (k+1)] at aux
    have hv : 2 * p ≤ 3 * (p-1) := by omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p - 1)
    nlinarith only [aux, Nat.mul_le_mul_left (p^(k+1)) hv]
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hr hs).mpr hrs).pow_left (a+1) |>.pow_right (b+1))]
  linarith only [Nat.mul_le_mul (single r a hr lr) (single s b hs ls)]

set_option maxHeartbeats 1200000 in
/-- A necessary inequality that covers arbitrary lower factorizations, with
no cutoff on the number of prime divisors. -/
theorem mixed_bound {x r s a b : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : 3 ≤ r) (ls : 3 ≤ s) (big : 81 ≤ r^a ∨ 81 ≤ s^b)
    (hφ : (r^(a+1)*s^(b+1)).totient = x.totient+12)
    (either : (x+6 = r^(a+1)*s^(b+1) ∧ σ 1 (r^(a+1)*s^(b+1)) = σ 1 x + 4) ∨
        (x+12 = r^(a+1)*s^(b+1) ∧ σ 1 (r^(a+1)*s^(b+1)) = σ 1 x + 12)) :
    r^a < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) ∨ s^b < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) := by
  have hdef := defect (a:=a) (b:=b) hr hs hrs
  dsimp at hdef
  have hsig := upper_sigma (a:=a) (b:=b) hr hs hrs lr ls
  have hphile := Nat.totient_le x
  have hpt : (r^(a+1)*s^(b+1)).totient = r^a*s^b*((r-1)*(s-1)) := by
    rw [Nat.totient_mul (((Nat.coprime_primes hr hs).mpr hrs).pow_left _ |>.pow_right _),
        Nat.totient_prime_pow hr (by omega : 0 < a+1),
        Nat.totient_prime_pow hs (by omega : 0 < b+1)]
    simp only [Nat.add_sub_cancel]
    ring
  have he : r^(a+1)*s^(b+1) = r^a*s^b*r*s := by ring
  have hax : 1 ≤ r^a := Nat.one_le_pow a r (by omega)
  have hbx : 1 ≤ s^b := Nat.one_le_pow b s (by omega)
  have hpos : 0 ≤ (σ 1 x:ℤ) := by positivity
  have hx := (moment x).2
  zify [hr.one_lt.le,hs.one_lt.le] at hdef hsig hphile hpt he hφ hax hbx
  have z : (r:ℤ)^a < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) ∨ (s:ℤ)^b < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) := by
    apply force_weight (r:ℤ) (s:ℤ) (r^a) (s^b) ((∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ)) _ _
      (by exact_mod_cast lr) (by exact_mod_cast ls) hax hbx (by positivity)
      (by exact_mod_cast big) _ _ hx
    · rcases either with ⟨eq,_⟩|⟨eq,_⟩ <;> zify at eq <;> linarith only [hφ,he,hpt,eq]
    · rw [hφ] at hdef
      rcases either with ⟨eq,eqs⟩|⟨eq,eqs⟩ <;> zify at eq eqs <;>
        rw [eqs,← eq] at hdef hsig <;> rw [← eq] at he <;>
        linarith only [hsig,hdef,he,hphile,hpos,show (0:ℤ) ≤ x by positivity]
  exact_mod_cast z

end MixedMoment

namespace MixedMoment

/-- A corollary covering both tasks. Once the odd exponent exceeds 1,
the lower side needs more weight than at least one repeat factor. -/
theorem large_d {x r s j d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (hj : 1 ≤ j) (hd : d%4 = 1) (hd1 : d ≠ 1)
    (hφ : (r^(2*j)*s^d).totient = x.totient+12)
    (either : (x+6 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 4) ∨
        (x+12 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 12)) :
    r^(2*j-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) ∨ s^(d-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) := by
  have hb : 81 ≤ s^(d-1) := calc
    81 = 3^4 := by decide
    _ ≤ s^4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ s^(d-1) := Nat.pow_le_pow_right (by omega) (by omega)
  apply mixed_bound hr hs hrs (by omega) (by omega) (Or.inr hb)
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.sub_add_cancel (by omega : 1 ≤ 2*j)]
      using hφ
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.sub_add_cancel (by omega : 1 ≤ 2*j)]
      using either

/-- In particular a squarefree lower number with three prime factors forces
the odd exponent to be exactly one, even on the half shift. -/
theorem odd_exponent_one {x r s j d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (hj : 1 ≤ j) (hd : d%4 = 1)
    (sq : Squarefree x) (hc : x.primeFactors.card ≤ 3)
    (hφ : (r^(2*j)*s^d).totient = x.totient+12)
    (either : (x+6 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 4) ∨
        (x+12 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 12)) :
    d = 1 := by
  by_contra bad
  have h := large_d hr hs hrs lr ls hj hd bad hφ either
  rw [squarefree_weight sq] at h
  have h1 : r^1 ≤ r^(2*j-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : s^1 ≤ s^(d-1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at h1 h2
  omega

end MixedMoment

/-
# Triple obstruction for the higher even powers in A056777

The lower member is a product of three distinct odd primes. The upper one
is r^(2*j)*s. For j at least two, we use an integer gap after eliminating
the largest prime on the lower side.
-/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace HighTriple

set_option maxHeartbeats 5000000 in
private theorem side (r s L : ℤ) (hr : 3 ≤ r) (hs : r+2 ≤ s) (hL : r^3 ≤ L) :
    let t := 2*(r-1)
    let m := (t+s+1)*L-(s+1)-2*t
    let M := t*L*(r+s-1)+m+t*7
    M^2 < 3*t*m*(L*r*s-12) := by
  dsimp
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+3 := ⟨r-3, by omega, by omega⟩
  obtain ⟨v,hv,ev⟩ : ∃ v : ℤ, 0 ≤ v ∧ s=r+2+v := ⟨s-r-2,by omega,by omega⟩
  obtain ⟨a,ha,ea⟩ : ∃ a : ℤ, 0 ≤ a ∧ L=r^3+a := ⟨L-r^3,by omega,by omega⟩
  have hp : 0 < 2*a^2*u^4 + 8*a^2*u^3*v + 40*a^2*u^3 + 2*a^2*u^2*v^2 + 70*a^2*u^2*v + 229*a^2*u^2 +
      10*a^2*u*v^2 + 192*a^2*u*v + 500*a^2*u + 11*a^2*v^2 + 160*a^2*v + 356*a^2 + 4*a*u^7
      + 16*a*u^6*v + 116*a*u^6 + 4*a*u^5*v^2 + 284*a*u^5*v + 1286*a*u^5 + 56*a*u^4*v^2 +
      2076*a*u^4*v + 7360*a*u^4 + 310*a*u^3*v^2 + 7952*a*u^3*v + 23782*a*u^3 +
      840*a*u^2*v^2 + 16706*a*u^2*v + 43226*a*u^2 + 1108*a*u*v^2 + 18054*a*u*v +
      40184*a*u + 568*a*v^2 + 7748*a*v + 14200*a + 2*u^10 + 8*u^9*v + 76*u^9 + 2*u^8*v^2
      + 214*u^8*v + 1219*u^8 + 46*u^7*v^2 + 2532*u^7*v + 11072*u^7 + 461*u^6*v^2 +
      17350*u^6*v + 63575*u^6 + 2622*u^5*v^2 + 75674*u^5*v + 241622*u^5 + 9235*u^4*v^2 +
      217170*u^4*v + 613979*u^4 + 20584*u^3*v^2 + 408428*u^3*v + 1022290*u^3 +
      28305*u^2*v^2 + 482886*u^2*v + 1051668*u^2 + 21924*u*v^2 + 323496*u*v + 586296*u +
      7316*v^2 + 92728*v + 125696 := by positivity
  rw [ea,ev,eu]
  linarith only [hp]

set_option maxHeartbeats 2000000 in
private theorem lower_bound (r s L : ℤ) (hr : 3 ≤ r) (hs : 3 ≤ s) (hL : r^3 ≤ L) :
    4*r*(2*(r-1)) < (2*(r-1)+s+1)*L-(s+1)-2*(2*(r-1)) := by
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+3 := ⟨r-3, by omega, by omega⟩
  obtain ⟨v,hv,ev⟩ : ∃ v : ℤ, 0 ≤ v ∧ s=v+3 := ⟨s-3,by omega,by omega⟩
  obtain ⟨a,ha,ea⟩ : ∃ a : ℤ, 0 ≤ a ∧ L=r^3+a := ⟨L-r^3,by omega,by omega⟩
  have hp : 0 < 2*a*u + a*v + 8*a + 2*u^4 + u^3*v + 26*u^3 + 9*u^2*v + 118*u^2 + 27*u*v + 226*u + 26*v +
      156 := by positivity
  rw [ea,ev,eu]
  linarith only [hp]

set_option maxHeartbeats 2000000 in
private theorem upper_bound (r s L : ℤ) (hr : 7 ≤ r) (hs : s+2 ≤ r) (hL : r^3 ≤ L) :
    let t := 2*(r-1)
    let m := (t+s+1)*L-(s+1)-2*t
    let M := t*L*(r+s-1)+m+t*7
    9*M < 4*r*(3*m-4*r*t) := by
  dsimp
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+7 := ⟨r-7, by omega, by omega⟩
  obtain ⟨b,hb,eb⟩ : ∃ b : ℤ, 0 ≤ b ∧ s=r-b-2 := ⟨r-s-2, by omega, by omega⟩
  obtain ⟨a,ha,ea⟩ : ∃ a : ℤ, 0 ≤ a ∧ L=r^3+a := ⟨L-r^3,by omega,by omega⟩
  have hp : 0 < 6*a*b*u + 33*a*b + 27*a*u + 162*a + 6*b*u^4 + 159*b*u^3 + 1575*b*u^2 + 6921*b*u + 11394*b
      + 27*u^4 + 697*u^3 + 6671*u^2 + 27958*u + 43152 := by positivity
  rw [ea,eb,eu]
  linarith only [hp]

private theorem final_bound (r : ℤ) (hr : 7 ≤ r) :
    2*(r-1)*(16*r^2+24*r+27)+(r-1)*(12*r-9) < 36*r^3 := by
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+7 := ⟨r-7, by omega, by omega⟩
  have h : 0 < 4*u^3 + 56*u^2 + 211*u + 150 := by positivity
  rw [eu]
  linarith only [h]

set_option maxHeartbeats 1400000 in
private theorem gap (r s L U V f g : ℤ) (hr : 7 ≤ r) (hs : 3 ≤ s) (hsr : s+2 ≤ r)
    (hL : r^3 ≤ L) (hU : 2 ≤ U) (hV : 0 ≤ V) (hV' : 4*V ≤ U^2)
    (cut : 3*U ≤ 4*r) (hf : (f=2 ∧ g=5) ∨ (f=0 ∧ g= -1))
    (div : 4 ∣ (2*(r-1)+s+1)*(U-1)-2*(r-1)*(r+s-1))
    (heq : L*((2*(r-1)+s+1)*(U-1)-2*(r-1)*(r+s-1)) =
      2*(r-1)*(U^2-V+g+f*(U-1))+(s+1)*(U-1)) : False := by
  have h0 : 0 < r^3 := by positivity
  have hn : 0 < U^2-V+g+f*(U-1) := by
    rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith [show 4 ≤ U^2 by nlinarith]
  have hp : 0 < L*((2*(r-1)+s+1)*(U-1)-2*(r-1)*(r+s-1)) := by
    rw [heq]
    have : 0 < r-1 := by omega
    have : 0 < U-1 := by omega
    positivity
  have hk : 4 ≤ (2*(r-1)+s+1)*(U-1)-2*(r-1)*(r+s-1) := by
    have h := pos_of_mul_pos_right hp (show 0 ≤ L by omega)
    omega
  have hq : 9*(U^2-V+g+f*(U-1)) ≤ 16*r^2+24*r+27 := by
    have h := pow_le_pow_left₀ (by omega : 0 ≤ 3*U) cut 2
    rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  have hz := mul_le_mul (by omega : s+1 ≤ r-1) (by omega : 9*(U-1) ≤ 12*r-9)
    (by omega : 0 ≤ 9*(U-1)) (by omega : 0 ≤ r-1)
  linarith only [heq, final_bound r hr, hz,
    mul_le_mul_of_nonneg_left hq (by omega : 0 ≤ 2*(r-1)),
    mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ L), hL]

set_option maxHeartbeats 1800000 in
private theorem impossible (r s L U V A B C f g : ℤ)
    (hr : 3 ≤ r) (hs : 3 ≤ s) (hr4 : 4 ∣ r-3) (hs4 : 4 ∣ s-3) (hrs : r ≠ s)
    (hL : r^3 ≤ L) (hU : 2 ≤ U) (hV : 0 ≤ V) (hV' : 4*V ≤ U^2)
    (hA : 3*U ≤ 2*A) (hB : B = U*(A-U)+V) (hC : 3*A*C ≤ B^2)
    (hf : (f=2 ∧ g=5) ∨ (f=0 ∧ g= -1))
    (sa : 2*(r-1)*A = (2*(r-1)+s+1)*L-(s+1)-2*(r-1)*f)
    (sb : B = L*(r+s-1)+A+g) (sc : L*r*s-12 ≤ C) : False := by
  let t := 2*(r-1)
  let m := (t+s+1)*L-(s+1)-2*t
  let M := t*L*(r+s-1)+m+t*7
  have ht : 0 < t := by dsimp [t]; omega
  have hm : 4*r*t < m := lower_bound r s L hr hs hL
  have mp : 0 < m := lt_trans (by positivity) hm
  have ha : m ≤ t*A ∧ t*A ≤ m+2*t := by
    change t*A = (t+s+1)*L-(s+1)-t*f at sa
    dsimp [m]
    rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith
  have hb : t*B ≤ M := by
    have hg : g ≤ 5 := by omega
    dsimp [M]
    rw [sb]
    linarith only [ha.2, mul_le_mul_of_nonneg_left hg ht.le]
  have a4 : 4*r < A := lt_of_mul_lt_mul_right (by linarith [ha.1] : 4*r*t < A*t) ht.le
  have bp : 0 ≤ B := by nlinarith [mul_nonneg (show 0 ≤ U by omega) (show 0 ≤ A-U by omega)]
  have hsr : s+2 ≤ r := by
    by_contra! bad
    have side' : M^2 < 3*t*m*(L*r*s-12) := side r s L hr (by omega) hL
    have pos : 0 ≤ L*r*s-12 := by
      have hl : 27 ≤ L := (show (3:ℤ)^3 ≤ r^3 from pow_le_pow_left₀ (by norm_num) hr 3).trans hL
      have h1 := mul_le_mul hl hr (by norm_num) (by omega)
      nlinarith [mul_le_mul h1 hs (by norm_num) (by nlinarith)]
    have hy := mul_le_mul ha.1 sc pos (le_trans mp.le ha.1)
    linarith only [side', mul_le_mul_of_nonneg_left hy ht.le, mul_le_mul_of_nonneg_left hC
      (sq_nonneg t), pow_le_pow_left₀ (by positivity : 0 ≤ t*B) hb 2]
  have hr7 : 7 ≤ r := by omega
  have cut : 3*U ≤ 4*r := by
    by_contra! hn
    have ub : 9*M < 4*r*(3*m-4*r*t) := upper_bound r s L hr7 hsr hL
    have hq := mul_nonneg (show 0 ≤ 3*U-4*r by omega) (show 0 ≤ 3*A-3*U-4*r by omega)
    have hq' : 4*r*(3*A-4*r) ≤ 9*B := by linarith only [hq,hB,hV]
    linarith only [ub,hb,mul_le_mul_of_nonneg_left hq' ht.le,
      mul_le_mul_of_nonneg_left ha.1 (by omega : 0 ≤ r)]
  have z1 : 4 ∣ 2*(r-1) := by omega
  have z2 : 4 ∣ 2*(r-1)+s+1 := by omega
  have div := dvd_sub (dvd_mul_of_dvd_left z2 (U-1)) (dvd_mul_of_dvd_left z1 (r+s-1))
  apply gap r s L U V f g hr7 hs hsr hL hU hV hV' cut hf div
  linear_combination -(U-1)*sa + 2*(r-1)*sb - 2*(r-1)*hB

private theorem upper_form {r s k : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (_hk : 1 ≤ k) :
    (r^(k+1)*s).totient = r^k*(r-1)*(s-1) ∧
    (r-1)*σ 1 (r^(k+1)*s) + (s+1) = r^k*r^2*(s+1) := by
  have hc := ((Nat.coprime_primes hr hs).mpr hrs).pow_left (k+1)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow hr (by omega : 0 < k+1),
    Nat.totient_prime hs, isMultiplicative_sigma.map_mul_of_coprime hc,
    show σ 1 s = s+1 by simpa using sigma_one_apply_prime_pow (i:=1) hs]
  have e : (r-1) * σ 1 (r^(k+1)) + 1 = r^(k+2) := by
    rw [sigma_one_apply_prime_pow hr, mul_comm (r-1)]
    obtain ⟨m,rfl⟩ : ∃ m, r=m+1 := ⟨r-1, by have := hr.one_lt; omega⟩
    simp only [Nat.add_sub_cancel]
    exact geom_sum_mul_add m (k+1+1)
  constructor
  · simp
  · calc
      _ = ((r-1) * σ 1 (r^(k+1)) + 1)*(s+1) := by ring
      _ = _ := by rw [e]; ring

set_option maxHeartbeats 2000000 in
theorem no_high {a b c r s k : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4=3) (ls : s%8=3) (hk : 3 ≤ k)
    (hφ : (r^(k+1)*s).totient = (a*b*c).totient + 12)
    (sh : (a*b*c+6 = r^(k+1)*s ∧ σ 1 (r^(k+1)*s) = σ 1 (a*b*c) + 4) ∨
          (a*b*c+12 = r^(k+1)*s ∧ σ 1 (r^(k+1)*s) = σ 1 (a*b*c) + 12)) : False := by
  have u := (Nat.coprime_primes ha hb).mpr hab
  have v := Nat.Coprime.mul_left ((Nat.coprime_primes ha hc).mpr hac)
    ((Nat.coprime_primes hb hc).mpr hbc)
  have primeSigma : ∀ p : ℕ, p.Prime → σ 1 p = p+1 := fun p h => by
    simpa using sigma_one_apply_prime_pow (i:=1) h
  obtain ⟨phi,sig⟩ := upper_form hr hs hrs (by omega : 1 ≤ k)
  rw [phi, Nat.totient_mul v, Nat.totient_mul u, Nat.totient_prime ha,
    Nat.totient_prime hb, Nat.totient_prime hc] at hφ
  rw [isMultiplicative_sigma.map_mul_of_coprime v, isMultiplicative_sigma.map_mul_of_coprime u,
    primeSigma _ ha, primeSigma _ hb, primeSigma _ hc] at sh
  have hL : (r:ℤ)^3 ≤ (r:ℤ)^k := pow_le_pow_right₀ (by omega) hk
  have h3 : (3:ℤ) ≤ r := by omega
  have h4 : (3:ℤ) ≤ s := by omega
  have h5 : (4:ℤ) ∣ (r:ℤ)-3 := by omega
  have h6 : (4:ℤ) ∣ (s:ℤ)-3 := by omega
  have hn : (r:ℤ) ≠ s := by omega
  have aa := ha.one_lt
  have bb := hb.one_lt
  have cc := hc.one_lt
  let A := (a:ℤ)+b+c
  let B := (a:ℤ)*b+a*c+b*c
  let C := (a:ℤ)*b*c
  have small : ∃ U V : ℤ, 2 ≤ U ∧ 0 ≤ V ∧ 4*V ≤ U^2 ∧ 3*U ≤ 2*A ∧ B = U*(A-U)+V := by
    dsimp [A,B]
    rcases le_total a b with h|h
    · rcases le_total b c with g|g
      · exact ⟨a+b,a*b,by omega,by positivity,by nlinarith [sq_nonneg ((a:ℤ)-b)],by omega,by ring⟩
      · exact ⟨a+c,a*c,by omega,by positivity,by nlinarith [sq_nonneg ((a:ℤ)-c)],by omega,by ring⟩
    · rcases le_total a c with g|g
      · exact ⟨a+b,a*b,by omega,by positivity,by nlinarith [sq_nonneg ((a:ℤ)-b)],by omega,by ring⟩
      · exact ⟨b+c,b*c,by omega,by positivity,by nlinarith [sq_nonneg ((b:ℤ)-c)],by omega,by ring⟩
  obtain ⟨U,V,c1,c2,c3,c4,c5⟩ := small
  have ne : 3*A*C ≤ B^2 := by
    dsimp [A,B,C]
    linarith only [sq_nonneg ((a:ℤ)*b-a*c), sq_nonneg ((a:ℤ)*b-b*c), sq_nonneg ((a:ℤ)*c-b*c)]
  zify [hr.one_lt.le,hs.one_lt.le,aa.le,bb.le,cc.le] at hφ sig
  rcases sh with ⟨e,g⟩|⟨e,g⟩
  · zify at g; rw [g] at sig
    zify at e
    rw [pow_succ (r:ℤ) k] at e
    apply impossible _ _ _ _ _ _ _ _ 2 5 h3 h4 h5 h6 hn hL c1 c2 c3 c4 c5 ne (by norm_num)
    all_goals dsimp [A,B,C] at *
    · linarith only [sig,congrArg (fun x : ℤ => ((r:ℤ)-1)*x) hφ,
        congrArg (fun x : ℤ => ((r:ℤ)-1)*x) e]
    · linarith only [hφ,e]
    · linarith only [e]
  · zify at g; rw [g] at sig
    zify at e
    rw [pow_succ (r:ℤ) k] at e
    apply impossible _ _ _ _ _ _ _ _ 0 (-1) h3 h4 h5 h6 hn hL c1 c2 c3 c4 c5 ne (by norm_num)
    all_goals dsimp [A,B,C] at *
    · linarith only [sig,congrArg (fun x : ℤ => ((r:ℤ)-1)*x) hφ,
        congrArg (fun x : ℤ => ((r:ℤ)-1)*x) e]
    · linarith only [hφ,e]
    · linarith only [e]

end HighTriple

namespace Frontiers
open Nat
open scoped ArithmeticFunction.sigma

/-- Both shifts, all allowed positive exponents, any three distinct odd primes. -/
theorem no_squarefree_three {x r s j d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (hj : 1 ≤ j) (hd : d%4 = 1)
    (sq : Squarefree x) (hc : x.primeFactors.card = 3) (odd : Odd x)
    (hφ : (r^(2*j)*s^d).totient = x.totient+12)
    (either : (x+6 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 4) ∨
        (x+12 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 12)) : False := by
  have hd1 := MixedMoment.odd_exponent_one hr hs hrs lr ls hj hd sq hc.le hφ either
  subst d
  obtain ⟨a,b,c,hab,hac,hbc,hset⟩ := Finset.card_eq_three.mp hc
  have pa : a.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp : a ∈ x.primeFactors)
  have pb : b.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp : b ∈ x.primeFactors)
  have pc : c.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp : c ∈ x.primeFactors)
  have ex : x = a*b*c := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sq,hset]
    simp [hab,hac,hbc,mul_assoc]
  rw [ex] at hφ either odd
  simp only [pow_one] at hφ either
  by_cases step : j = 1
  · subst j
    exact MixedTriple.no_triple pa pb pc hab hac hbc hr hs hrs lr ls odd hφ either
  · obtain ⟨k,hk,e⟩ : ∃ k : ℕ, 3 ≤ k ∧ 2*j = k+1 := ⟨2*j-1,by omega,by omega⟩
    rw [e] at hφ either
    exact HighTriple.no_high pa pb pc hab hac hbc hr hs hrs lr ls hk hφ either

end Frontiers

/- Four distinct primes give four different proper divisors. -/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace FourFactors

/-- For a divisor p > 1 of m, the loss m − φ(m) is at least m/p. -/
private theorem loss (p v : ℕ) (hp : 1 < p) (hv : 0 < v) :
    v ≤ p*v - (p*v).totient := by
  have hlt : v < p*v := by nlinarith
  have sub : v.divisors ⊆ (p*v).divisors.erase (p*v) := by
    intro d hd
    have dvd := (mem_divisors.mp hd).1
    exact Finset.mem_erase.mpr ⟨(lt_of_le_of_lt (Nat.le_of_dvd hv dvd) hlt).ne,
      mem_divisors.mpr ⟨dvd.trans (dvd_mul_left v p), by omega⟩⟩
  have w := Finset.sum_le_sum_of_subset_of_nonneg (f:=Nat.totient) sub (by intros; omega)
  have z := Finset.sum_erase_add (p*v).divisors Nat.totient (Nat.mem_divisors_self _ (by omega))
  rw [Nat.sum_totient] at z w
  omega

private theorem loss_sum (x : ℕ) (hx : 0 < x) :
    (∑ v ∈ x.divisors.erase x, (v-v.totient)) + 2*x = σ 1 x + x.totient := by
  have h := Finset.sum_erase_add x.divisors (fun v => v-v.totient) (Nat.mem_divisors_self x hx.ne')
  have g : (∑ v ∈ x.divisors, (v-v.totient)) + ∑ v ∈ x.divisors, v.totient =
      ∑ v ∈ x.divisors, v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (Nat.totient_le v))
  rw [Nat.sum_totient,← sigma_one_apply] at g
  have ht := Nat.totient_le x
  omega

private theorem four_terms {x a b c d k : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hk : 0 < k) (eq : x = a*b*c*d*k) :
    16*(x:ℤ) ≤ ((σ 1 x : ℤ)+x.totient-2*x)^2 := by
  have hx : 0 < x := eq.symm ▸ (by positivity : 0 < a*b*c*d*k)
  let A := b*(c*d*k)
  let B := a*(c*d*k)
  let C := d*(a*b*k)
  let D := c*(a*b*k)
  have ea : a*A=x := by dsimp [A]; rw [eq]; ring
  have eb : b*B=x := by dsimp [B]; rw [eq]; ring
  have ec : c*C=x := by dsimp [C]; rw [eq]; ring
  have ed : d*D=x := by dsimp [D]; rw [eq]; ring
  have mem : ∀ {p v : ℕ}, 1 < p → p*v=x → v ∈ x.divisors.erase x := by
    intro p v hp e
    apply Finset.mem_erase.mpr
    exact ⟨by nlinarith, mem_divisors.mpr ⟨⟨p,by nlinarith⟩,hx.ne'⟩⟩
  have ne : ∀ {p q v w : ℕ}, p ≠ q → p*v=x → q*w=x → v ≠ w := by
    rintro p q v w h e f rfl
    exact h (Nat.eq_of_mul_eq_mul_right (by by_contra! t; rw [show v=0 by omega,mul_zero] at e; omega)
      (e.trans f.symm))
  have sub : ({A,B,C,D} : Finset ℕ) ⊆ x.divisors.erase x := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem ha ea,mem hb eb,mem hc ec,mem hd ed⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ => v-v.totient) sub (by intros; omega)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    ne hab ea eb,ne hac ea ec,ne had ea ed,ne hbc eb ec,ne hbd eb ed,ne hcd ec ed,
    or_self, not_false_eq_true, Finset.sum_singleton] at sum
  have qa : c*d*k ≤ A-A.totient := loss _ _ hb (by positivity)
  have qb : c*d*k ≤ B-B.totient := loss _ _ ha (by positivity)
  have qc : a*b*k ≤ C-C.totient := loss _ _ hd (by positivity)
  have qd : a*b*k ≤ D-D.totient := loss _ _ hc (by positivity)
  have low : 2*(c*d*k+a*b*k)+2*x ≤ σ 1 x + x.totient := by
    have := loss_sum x hx
    omega
  have big : x ≤ (a*b*k)*(c*d*k) := by
    calc
      x ≤ x*k := Nat.le_mul_of_pos_right _ hk
      _ = _ := by rw [eq]; ring
  zify at low big
  have z := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ 2*(c*d*k+a*b*k))
    (show (2:ℤ)*(c*d*k+a*b*k) ≤ (σ 1 x : ℤ)+x.totient-2*x by linarith only [low]) 2
  linarith only [z,big,sq_nonneg ((a:ℤ)*b*k-c*d*k)]

/-- For at least four distinct prime factors, the excess is at least four
times the square root of the argument, even if some primes repeat. -/
theorem excess {x : ℕ} (hx : 0 < x) (hcnt : 4 ≤ x.primeFactors.card) :
    16*(x:ℤ) ≤ ((σ 1 x : ℤ)+x.totient-2*x)^2 := by
  obtain ⟨d,dd⟩ := Finset.card_pos.mp (by omega : 0 < x.primeFactors.card)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp
    (show 2 < (x.primeFactors.erase d).card by rw [Finset.card_erase_of_mem dd]; omega)
  obtain ⟨had,da⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbd,db⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcd,dc⟩ := Finset.mem_erase.mp hc
  obtain ⟨pa,xa,_⟩ := Nat.mem_primeFactors.mp da
  obtain ⟨pb,xb,_⟩ := Nat.mem_primeFactors.mp db
  obtain ⟨pc,xc,_⟩ := Nat.mem_primeFactors.mp dc
  obtain ⟨pd,xd,_⟩ := Nat.mem_primeFactors.mp dd
  have dvd1 := ((Nat.coprime_primes pa pb).mpr hab).mul_dvd_of_dvd_of_dvd xa xb
  have dvd2 := (Nat.Coprime.mul_left ((Nat.coprime_primes pa pc).mpr hac)
    ((Nat.coprime_primes pb pc).mpr hbc)).mul_dvd_of_dvd_of_dvd dvd1 xc
  obtain ⟨k,eq⟩ := ((Nat.Coprime.mul_left ((Nat.coprime_primes pa pd).mpr had)
    ((Nat.coprime_primes pb pd).mpr hbd)).mul_left
    ((Nat.coprime_primes pc pd).mpr hcd)).mul_dvd_of_dvd_of_dvd dvd2 xd
  exact four_terms pa.one_lt pb.one_lt pc.one_lt pd.one_lt hab hac had hbc hbd hcd
    (by by_contra! t; rw [show k=0 by omega,mul_zero] at eq; omega) eq

end FourFactors

/- Applying the excess and the common power of two to the exponent pair (2,1). -/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace FourFactors

private theorem low (r s : ℤ) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (e : 16*(r^2*s-12) ≤ (2*r+s+1)^2) : 9*r^2 < s := by
  by_contra! bad
  have aux := mul_nonneg (by omega : 0 ≤ s-3) (by omega : 0 ≤ 9*r^2-s)
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+3 := ⟨r-3,by omega,by omega⟩
  obtain ⟨v,hv,ev⟩ : ∃ v : ℤ, 0 ≤ v ∧ s=v+3 := ⟨s-3,by omega,by omega⟩
  have h : 0 < 7*u^2*v + 44*u^2 + 38*u*v + 248*u + 46*v + 140 := by positivity
  rw [eu,ev] at e aux
  linarith only [e,aux,h]

private theorem large_moment (r s : ℤ) (hr : 7 ≤ r) (hs : 9*r^2 < s) :
    (r-1)*(r^4+4*r^2*s+8*r^2+r*s^2+8*r*s+15*r+12*s) < (r^2+r*s-r)^2 := by
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+7 := ⟨r-7,by omega,by omega⟩
  obtain ⟨v,hv,ev⟩ : ∃ v : ℤ, 0 ≤ v ∧ s=9*r^2+v := ⟨s-9*r^2,by omega,by omega⟩
  have h : 0 < 62*u^5 + 2118*u^4 + 16*u^3*v + 28878*u^3 + 330*u^2*v +
      196508*u^2 + u*v^2 + 2264*u*v + 667647*u + 7*v^2 + 5178*v + 906507 := by positivity
  rw [ev,eu]
  linarith only [h]

set_option maxHeartbeats 1200000 in
private theorem large_pow {r : ℕ} (hr : 19 ≤ r) :
    2*r^4 + 8*r^2 + 14*r + 12 < 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2 r]
    obtain ⟨u,eu⟩ : ∃ u : ℕ, r=u+19 := ⟨r-19,by omega⟩
    rw [eu] at ih ⊢
    have q : 0 < 2*u^4 + 144*u^3 + 3872*u^2 + 46046*u + 204124 := by omega
    linarith only [ih,q]

private theorem nodiv {r : ℕ} (hr : 7 ≤ r) (lr : r%4 = 3)
    (div : 2^r ∣ 2*r^4 + 8*r^2 + 14*r + 12 ∨ 2^r ∣ 2*r^4 + 22*r + 12) : False := by
  by_cases h : 19 ≤ r
  · have a := large_pow h
    have b : 2*r^4 + 22*r + 12 < 2^r := by nlinarith
    rcases div with d|d <;> have := Nat.le_of_dvd (by positivity) d <;> omega
  · have e : r=7 ∨ r=11 ∨ r=15 := by omega
    rcases e with rfl|rfl|rfl <;> revert div <;> decide

/-- The totient and divisor sum have at least one factor of 2 per prime
when the argument is odd and squarefree. -/
theorem powers {x : ℕ} (odd : Odd x) (sq : Squarefree x) :
    2^x.primeFactors.card ∣ x.totient ∧ 2^x.primeFactors.card ∣ σ 1 x := by
  have xp := odd.pos
  have e : x / (∏ p ∈ x.primeFactors, p) = 1 := by
    rw [Nat.prod_primeFactors_of_squarefree sq,Nat.div_self xp]
  have o : ∀ p ∈ x.primeFactors, Odd p := fun _ hp => odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  constructor
  · rw [Nat.totient_eq_div_primeFactors_mul,e,one_mul,← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have := Nat.odd_iff.mp (o _ hp)
    omega
  · have z :=
      OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1.A056777Squarefree.two_pow_card_odd_exponents_dvd_sigma
        xp.ne'
    have f : (x.primeFactors.filter fun p => p ≠ 2 ∧ Odd (x.factorization p)) = x.primeFactors := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have lo := pp.factorization_pos_of_dvd xp.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hi := sq.natFactorization_le_one p
      have := Nat.odd_iff.mp (o p hp)
      exact ⟨by omega, Nat.odd_iff.mpr (by omega)⟩
    rwa [f] at z

/-- Remove the single-power prime. Any common divisor has to divide
a polynomial that depends on r only. -/
theorem eliminant {r s x k : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (phi : r*(r-1)*(s-1) = x.totient+12)
    (sig : (r^2+r+1)*(s+1) = σ 1 x + 4 ∨ (r^2+r+1)*(s+1) = σ 1 x + 12)
    (hk : k ∣ x.totient) (hk' : k ∣ σ 1 x) :
    k ∣ 2*r^4 + 8*r^2 + 14*r + 12 ∨ k ∣ 2*r^4 + 22*r + 12 := by
  have dvd := Nat.dvd_sub (dvd_mul_of_dvd_right hk' (r*(r-1))) (dvd_mul_of_dvd_right hk (r^2+r+1))
  rcases sig with g|g
  · left
    convert dvd using 1
    symm
    apply Nat.sub_eq_of_eq_add
    zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at phi g ⊢
    linear_combination ((r:ℤ)^2+r+1)*phi - ((r:ℤ)*(r-1))*g
  · right
    convert dvd using 1
    symm
    apply Nat.sub_eq_of_eq_add
    zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at phi g ⊢
    linear_combination ((r:ℤ)^2+r+1)*phi - ((r:ℤ)*(r-1))*g

end FourFactors

namespace FourFactors

/-- At r = 3 the smaller argument has a single factor 3 and, after
removing it, the remaining composite has too small a cototient. -/
private theorem small {x s : ℕ} (h : 19 ≤ s)
    (phi : 3*(3-1)*(s-1) = x.totient+12) (eq : x+6=3^2*s ∨ x+12=3^2*s) : False := by
  obtain ⟨v,ev⟩ : 3 ∣ x := by omega
  have hv : 53 ≤ v := by omega
  have cop : ¬3 ∣ v := by omega
  rw [ev, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three cop] at phi
  have bad : ¬v.Prime := by
    intro p
    rw [Nat.totient_prime p] at phi
    omega
  have hm := Nat.minFac_le_div (by omega : 0 < v) bad
  have hd := Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have hp := (Nat.minFac_prime (show v ≠ 1 by omega)).one_lt
  have h0 : 0 < v/v.minFac := by omega
  have z := loss _ _ hp h0
  rw [hd] at z
  nlinarith [Nat.mul_le_mul (show v.minFac ≤ 7 by omega) (show v/v.minFac ≤ 7 by omega)]

private theorem force_card {x r s : ℕ} (hr : 7 ≤ r) (hs : 3 ≤ s)
    (big : 9*r^2 < s) (sq : Squarefree x)
    (phi : r*(r-1)*(s-1) = x.totient+12)
    (sh : (x+6=r^2*s ∧ (r^2+r+1)*(s+1) = σ 1 x + 4) ∨
          (x+12=r^2*s ∧ (r^2+r+1)*(s+1) = σ 1 x + 12)) : r ≤ x.primeFactors.card := by
  have hm := MixedMoment.moment x
  rw [MixedMoment.squarefree_weight sq] at hm
  zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at phi big
  have hi := large_moment r s (by omega) big
  have core : (r:ℤ)^2 + r*s-r ≤ (x:ℤ)-x.totient ∧
      (x:ℤ)^2 - (σ 1 x:ℤ)*x.totient ≤
      (r:ℤ)^4+4*r^2*s+8*r^2+r*s^2+8*r*s+15*r+12*s := by
    rcases sh with ⟨e,g⟩|⟨e,g⟩ <;> zify at e g
    · constructor
      · linarith only [e,phi]
      · rw [show (x:ℤ)=(r:ℤ)^2*s-6 by linarith only [e],
          show (σ 1 x:ℤ)=((r:ℤ)^2+r+1)*(s+1)-4 by linarith only [g],
          show (x.totient:ℤ)=(r:ℤ)*(r-1)*(s-1)-12 by linarith only [phi]]
        exact le_of_eq (by ring)
    · constructor
      · linarith only [e,phi]
      · rw [show (x:ℤ)=(r:ℤ)^2*s-12 by linarith only [e],
          show (σ 1 x:ℤ)=((r:ℤ)^2+r+1)*(s+1)-12 by linarith only [g],
          show (x.totient:ℤ)=(r:ℤ)*(r-1)*(s-1)-12 by linarith only [phi]]
        have y : 0 ≤ 4*(r:ℤ)^2*s := by positivity
        nlinarith only [y,show (7:ℤ) ≤ r by omega,show (3:ℤ) ≤ s by omega]
  by_contra! bad
  have nn : 0 ≤ (r:ℤ)^2+r*s-r := by nlinarith
  have z := mul_le_mul (show (x.primeFactors.card:ℤ) ≤ (r:ℤ)-1 by omega) core.2 hm.1 (by omega)
  exact (not_lt_of_ge ((pow_le_pow_left₀ nn core.1 2).trans (hm.2.trans z))) hi

/-- No squarefree lower argument with four or more prime factors can
be paired with r²s, for either of the two jumps. -/
theorem no_four {x r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (sq : Squarefree x) (hc : 4 ≤ x.primeFactors.card)
    (odd : Odd x) (hφ : (r^2*s).totient = x.totient+12)
    (either : (x+6 = r^2*s ∧ σ 1 (r^2*s) = σ 1 x + 4) ∨
          (x+12 = r^2*s ∧ σ 1 (r^2*s) = σ 1 x + 12)) : False := by
  have cp := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 2
  rw [Nat.totient_mul cp, Nat.totient_prime_pow hr (by decide : 0 < 2),
    show 2-1=1 by decide, pow_one, Nat.totient_prime hs] at hφ
  have sqr : σ 1 (r^2) = r^2+r+1 := by
    rw [sigma_one_apply_prime_pow hr]
    simp [Finset.sum_range_succ]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime cp, sqr,
    show σ 1 s = s+1 by simpa using sigma_one_apply_prime_pow (i:=1) hs] at either
  have big : 9*r^2 < s := by
    have h := excess odd.pos hc
    zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at hφ
    have pos : (0:ℤ) ≤ 2*r+s-3 := by omega
    have sub : (2:ℤ)*r+s-3 ≤ (σ 1 x:ℤ)+x.totient-2*x ∧
        (σ 1 x:ℤ)+x.totient-2*x ≤ 2*r+s+1 ∧ (r:ℤ)^2*s-12 ≤ x := by
      rcases either with ⟨e,g⟩|⟨e,g⟩ <;> zify at e g <;>
        refine ⟨?_,?_,?_⟩ <;> linarith only [e,g,hφ]
    have z := pow_le_pow_left₀ (pos.trans sub.1) sub.2.1 2
    exact_mod_cast low r s (by omega) (by omega) (by linarith only [z,h,sub.2.2])
  by_cases h3 : r=3
  · subst r
    exact small (by omega) hφ (either.imp And.left And.left)
  have u := force_card (by omega : 7 ≤ r) (by omega) big sq hφ either
  have v := powers odd sq
  have w := Nat.pow_dvd_pow 2 u
  exact nodiv (by omega) lr (eliminant (by omega) (by omega) hφ (either.imp And.right And.right)
    (dvd_trans w v.1) (dvd_trans w v.2))

end FourFactors

namespace FourFactors

/-- Two different proper divisors provide a lower bound even with repeated primes. -/
private theorem two_terms {x a b c d k : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (hac : a ≠ c) (hk : 0 < k) (eq : x = a*b*c*d*k) :
    4*(x:ℤ) ≤ ((σ 1 x : ℤ)+x.totient-2*x)^2 := by
  have hx : 0 < x := eq.symm ▸ (by positivity : 0 < a*b*c*d*k)
  let A := b*(c*d*k)
  let C := d*(a*b*k)
  have ea : a*A=x := by dsimp [A]; rw [eq]; ring
  have ec : c*C=x := by dsimp [C]; rw [eq]; ring
  have mem : ∀ {p v : ℕ}, 1 < p → p*v=x → v ∈ x.divisors.erase x := by
    intro p v hp e
    apply Finset.mem_erase.mpr
    exact ⟨by nlinarith, mem_divisors.mpr ⟨⟨p,by nlinarith⟩,hx.ne'⟩⟩
  have ne : A ≠ C := by
    intro h
    rw [h] at ea
    exact hac (Nat.eq_of_mul_eq_mul_right (by dsimp [C]; positivity) (ea.trans ec.symm))
  have sub : ({A,C} : Finset ℕ) ⊆ x.divisors.erase x := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem ha ea,mem hc ec⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ => v-v.totient) sub (by intros; omega)
  rw [Finset.sum_pair ne] at sum
  have qa : c*d*k ≤ A-A.totient := loss _ _ hb (by positivity)
  have qc : a*b*k ≤ C-C.totient := loss _ _ hd (by positivity)
  have low : c*d*k+a*b*k+2*x ≤ σ 1 x + x.totient := by
    have := loss_sum x hx
    omega
  have big : x ≤ (a*b*k)*(c*d*k) := by
    calc
      x ≤ x*k := Nat.le_mul_of_pos_right _ hk
      _ = _ := by rw [eq]; ring
  zify at low big
  have z := pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ c*d*k+a*b*k)
    (show (c:ℤ)*d*k+a*b*k ≤ (σ 1 x : ℤ)+x.totient-2*x by linarith only [low]) 2
  linarith only [z,big,sq_nonneg ((a:ℤ)*b*k-c*d*k)]

/-- If x is not squarefree and has at least three distinct primes, then the
excess is at least twice the square root of x. -/
theorem repeated_excess {x : ℕ} (hx : 0 < x) (hcnt : 3 ≤ x.primeFactors.card)
    (bad : ¬ Squarefree x) : 4*(x:ℤ) ≤ ((σ 1 x : ℤ)+x.totient-2*x)^2 := by
  rw [Nat.squarefree_iff_factorization_le_one hx.ne'] at bad
  push Not at bad
  obtain ⟨a,ha⟩ := bad
  have pa : a.Prime := by
    by_contra hn
    have h := (Nat.factorization_eq_zero_iff x a).mpr (.inl hn)
    omega
  have da := (pa.pow_dvd_iff_le_factorization hx.ne').mpr (show 2 ≤ x.factorization a by omega)
  have ma : a ∈ x.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pa,dvd_trans (dvd_pow_self a (by decide : 2 ≠ 0)) da,hx.ne'⟩
  obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp
    (show 1 < (x.primeFactors.erase a).card by rw [Finset.card_erase_of_mem ma]; omega)
  obtain ⟨hca,mc⟩ := Finset.mem_erase.mp hc
  obtain ⟨hda,md⟩ := Finset.mem_erase.mp hd
  obtain ⟨pc,dc,_⟩ := Nat.mem_primeFactors.mp mc
  obtain ⟨pd,dd,_⟩ := Nat.mem_primeFactors.mp md
  have dac := (((Nat.coprime_primes pa pc).mpr hca.symm).pow_left 2).mul_dvd_of_dvd_of_dvd da dc
  obtain ⟨k,eq⟩ := ((((Nat.coprime_primes pa pd).mpr hda.symm).pow_left 2).mul_left
    ((Nat.coprime_primes pc pd).mpr hcd)).mul_dvd_of_dvd_of_dvd dac dd
  rw [sq] at eq
  exact two_terms pa.one_lt pa.one_lt pc.one_lt pd.one_lt hca.symm
    (by by_contra! t; rw [show k=0 by omega,mul_zero] at eq; omega) eq

/-- A repeated prime cannot be too small when the single-power prime is large. -/
private theorem factor_floor {x r s p : ℕ} (hr : 7 ≤ r) (big : r^2 < s)
    (phi : r*(r-1)*(s-1) = x.totient+12)
    (sh : x+6=r^2*s ∨ x+12=r^2*s) (hp : p ∈ x.primeFactors) : r ≤ p := by
  obtain ⟨pp,dp,hx⟩ := Nat.mem_primeFactors.mp hp
  have eq := Nat.mul_div_cancel' dp
  have t := loss p (x/p) pp.one_lt (Nat.div_pos (Nat.le_of_dvd (by omega) dp) pp.pos)
  rw [eq] at t
  by_contra! bad
  have v := Nat.mul_le_mul (show p ≤ r-1 by omega) t
  rw [eq] at v
  have hs : 1 ≤ s := by omega
  have base := Nat.totient_le x
  zify [show 1 ≤ r by omega,hs,base] at phi v big
  have g : (r:ℤ)^2*s-12 ≤ x ∧ (x:ℤ)-x.totient ≤ (r:ℤ)^2+r*s-r+6 := by
    rcases sh with h|h <;> zify at h <;> constructor <;> linarith only [h,phi]
  have lo : 0 < 2*(r:ℤ)^2-7*r-6 := by nlinarith
  linarith only [v,g.1,lo,mul_le_mul_of_nonneg_left g.2 (by omega : 0 ≤ (r:ℤ)-1),
    mul_lt_mul_of_pos_left big (by omega : (0:ℤ) < r)]

/-- Every extra copy contributes at least r to the repeated part. -/
theorem repeat_floor {x r : ℕ} (hx : 0 < x) (floor : ∀ p ∈ x.primeFactors, r ≤ p) :
    r^(∑ p ∈ x.primeFactors, (x.factorization p-1)) ≤ x / (∏ p ∈ x.primeFactors, p) := by
  have pos : 0 < ∏ p ∈ x.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  rw [Nat.le_div_iff_mul_le pos,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx.ne']
  apply Finset.prod_le_prod'
  intro p hp
  have lo := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hx.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  have e : p^(x.factorization p-1)*p=p^x.factorization p := by
    rw [← pow_succ, Nat.sub_add_cancel lo]
  exact le_trans (Nat.mul_le_mul_right p (Nat.pow_le_pow_left (floor p hp) _)) e.le

/-- For r²s the upper bound on the repeated part can be made independent of s. -/
private theorem repeat_ceiling {x r s : ℕ} (hr : 7 ≤ r) (hs : 3 ≤ s)
    (phi : r*(r-1)*(s-1) = x.totient+12)
    (sh : x+6=r^2*s ∨ x+12=r^2*s) : x / (∏ p ∈ x.primeFactors, p) < r^3 := by
  let c := x / (∏ p ∈ x.primeFactors, p)
  have cd : c ∣ x := Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd x)
  have cp : c ∣ x.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _
  have dvd := Nat.dvd_sub (dvd_mul_of_dvd_right cd (r-1)) (dvd_mul_of_dvd_right cp r)
  have small : 0 < (r-1)*x-r*x.totient ∧ (r-1)*x-r*x.totient < r^3 := by
    have bal : (r-1)*x = r*x.totient + (r^2*(r-1)+6*r+6) ∨
        (r-1)*x = r*x.totient + (r^2*(r-1)+12) := by
      zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at phi ⊢
      rcases sh with h|h
      · left
        zify at h
        linear_combination ((r:ℤ)-1)*h + (r:ℤ)*phi
      · right
        zify at h
        linear_combination ((r:ℤ)-1)*h + (r:ℤ)*phi
    have u : r^2*(r-1)+6*r+6 < r^3 := by
      zify [show 1 ≤ r by omega]
      nlinarith [show (7:ℤ) ≤ r by omega]
    omega
  exact lt_of_le_of_lt (Nat.le_of_dvd small.1 dvd) small.2

end FourFactors

namespace FourFactors

private theorem lower_s (r s : ℤ) (hr : 7 ≤ r) (hs : 3 ≤ s)
    (e : 4*(r^2*s-12) ≤ (2*r+s+1)^2) : r^2 < s := by
  by_contra! bad
  have aux := mul_nonneg (by omega : 0 ≤ s-3) (by omega : 0 ≤ r^2-s)
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ r=u+7 := ⟨r-7,by omega,by omega⟩
  obtain ⟨v,hv,ev⟩ : ∃ v : ℤ, 0 ≤ v ∧ s=v+3 := ⟨s-3,by omega,by omega⟩
  have h : 0 < 3*u^2*v + 8*u^2 + 38*u*v + 96*u + 114*v + 216 := by positivity
  rw [eu,ev] at e aux
  linarith only [e,aux,h]

/-- With r²s on top, a nonsquarefree lower member has at most two
extra prime factors counted with multiplicity, and no small factor. -/
theorem few_repetitions {x r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (bad : ¬ Squarefree x) (hc : 3 ≤ x.primeFactors.card)
    (odd : Odd x) (hφ : (r^2*s).totient = x.totient+12)
    (either : (x+6 = r^2*s ∧ σ 1 (r^2*s) = σ 1 x + 4) ∨
          (x+12 = r^2*s ∧ σ 1 (r^2*s) = σ 1 x + 12)) :
    7 ≤ r ∧ r^2 < s ∧ (∀ p ∈ x.primeFactors, r ≤ p) ∧
      (∑ p ∈ x.primeFactors, (x.factorization p-1)) ≤ 2 := by
  have cp := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 2
  rw [Nat.totient_mul cp, Nat.totient_prime_pow hr (by decide : 0 < 2),
    show 2-1=1 by decide, pow_one, Nat.totient_prime hs] at hφ
  have sqr : σ 1 (r^2) = r^2+r+1 := by
    rw [sigma_one_apply_prime_pow hr]
    simp [Finset.sum_range_succ]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime cp, sqr,
    show σ 1 s = s+1 by simpa using sigma_one_apply_prime_pow (i:=1) hs] at either
  have gap := either.imp And.left And.left
  have cmp : 4*((r:ℤ)^2*s-12) ≤ (2*(r:ℤ)+s+1)^2 := by
    have h := repeated_excess odd.pos hc bad
    zify [show 1 ≤ r by omega,show 1 ≤ s by omega] at hφ
    have pos : (0:ℤ) ≤ 2*r+s-3 := by omega
    have sub : (2:ℤ)*r+s-3 ≤ (σ 1 x:ℤ)+x.totient-2*x ∧
        (σ 1 x:ℤ)+x.totient-2*x ≤ 2*r+s+1 ∧ (r:ℤ)^2*s-12 ≤ x := by
      rcases either with ⟨e,g⟩|⟨e,g⟩ <;> zify at e g <;>
        refine ⟨?_,?_,?_⟩ <;> linarith only [e,g,hφ]
    have z := pow_le_pow_left₀ (pos.trans sub.1) sub.2.1 2
    linarith only [z,h,sub.2.2]
  by_cases h3 : r=3
  · subst r
    have s19 : 19 ≤ s := by
      by_contra! bads
      have : s = 11 := by omega
      subst s
      norm_num at cmp
    exact False.elim (small s19 hφ gap)
  have hr7 : 7 ≤ r := by omega
  have big : r^2 < s := by exact_mod_cast lower_s r s (by omega) (by omega) cmp
  have floor : ∀ p ∈ x.primeFactors, r ≤ p := fun _ hp => factor_floor hr7 big hφ gap hp
  refine ⟨hr7,big,floor,?_⟩
  have h := (repeat_floor odd.pos floor).trans_lt (repeat_ceiling hr7 (by omega) hφ gap)
  by_contra! bad'
  exact (not_le_of_gt h) (Nat.pow_le_pow_right hr.pos bad')

end FourFactors

namespace Frontiers
open MixedMoment
open scoped ArithmeticFunction.sigma

/-- Both problems force these additional restrictions. -/
theorem remaining {x r s j d : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (lr : r%4 = 3) (ls : s%8 = 3) (hj : 1 ≤ j) (hd : d%4 = 1)
    (cnt : 3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card)
    (odd : Odd x) (hφ : (r^(2*j)*s^d).totient = x.totient+12)
    (either : (x+6 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 4) ∨
        (x+12 = r^(2*j)*s^d ∧ σ 1 (r^(2*j)*s^d) = σ 1 x + 12)) :
    (¬ Squarefree x ∨ (4 ≤ x.primeFactors.card ∧ (j ≠ 1 ∨ d ≠ 1))) ∧
    (d = 1 ∨ r^(2*j-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) ∨ s^(d-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ)) ∧
    (j = 1 → d = 1 → 7 ≤ r ∧ r^2 < s ∧ (∀ p ∈ x.primeFactors, r ≤ p) ∧
      (∑ p ∈ x.primeFactors, (x.factorization p-1)) ≤ 2) := by
  have hc : 3 ≤ x.primeFactors.card := cnt.trans (Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨?_,?_,?_⟩
  · by_cases sq : Squarefree x
    · right
      have lower : 4 ≤ x.primeFactors.card := by
        by_contra! bad
        exact no_squarefree_three hr hs hrs lr ls hj hd sq (by omega) odd hφ either
      refine ⟨lower, ?_⟩
      by_contra! bad
      obtain ⟨rfl,rfl⟩ := bad
      simp only [mul_one,pow_one] at hφ either
      exact FourFactors.no_four hr hs hrs lr ls sq lower odd hφ either
    · exact Or.inl sq
  · by_cases hd1 : d=1
    · exact Or.inl hd1
    · exact Or.inr (large_d hr hs hrs lr ls hj hd hd1 hφ either)
  · rintro rfl rfl
    have bad : ¬ Squarefree x := by
      intro sq
      by_cases three : x.primeFactors.card = 3
      · exact no_squarefree_three hr hs hrs lr ls hj hd sq three odd hφ either
      · simp only [mul_one,pow_one] at hφ either
        exact FourFactors.no_four hr hs hrs lr ls sq (by omega) odd hφ either
    simp only [mul_one,pow_one] at hφ either
    exact FourFactors.few_repetitions hr hs hrs lr ls bad hc odd hφ either

end Frontiers

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R2.H1.R1.lean (@kumagi)

namespace SixResidues
open Finset ArithmeticFunction
private theorem sqmod {p : ℕ} (hp2 : ¬ 2 ∣ p) (hp3 : ¬ 3 ∣ p) :
    p ^ 2 ≡ 1 [MOD 24] := by
  have small (a : ℕ) (ha : a < 24) (h2 : a % 2 ≠ 0) (h3 : a % 3 ≠ 0) :
      a ^ 2 % 24 = 1 := by interval_cases a <;> norm_num at *
  change p ^ 2 % 24 = 1
  rw [Nat.pow_mod]
  apply small _ (Nat.mod_lt _ (by decide)) <;> omega

theorem joint {u : ℕ} (odd : Odd u) (h3 : ¬ 3 ∣ u) :
    24 ^ (u.primeFactors.filter fun p => Odd (u.factorization p)).card ∣ u.totient * σ 1 u := by
  have hn : u ≠ 0 := by rintro rfl; simp at h3
  let S := u.primeFactors.filter fun p => Odd (u.factorization p)
  let A (p : ℕ) := p ^ (u.factorization p - 1) * (p - 1)
  let B (p : ℕ) := ∑ i ∈ range (u.factorization p + 1), p ^ i
  have hp (p : ℕ) (h : p ∈ S) : 24 ∣ A p * B p := by
    obtain ⟨mem, k, he⟩ := mem_filter.mp h
    have hd := Nat.dvd_of_mem_primeFactors mem
    have htwo : ¬ 2 ∣ p := fun h => odd.not_two_dvd_nat (h.trans hd)
    have ht := sqmod htwo (fun h => h3 (h.trans hd))
    have hpow : p ^ (u.factorization p + 1) ≡ 1 [MOD 24] := by
      rw [show u.factorization p + 1 = 2 * (k + 1) by omega, pow_mul]
      simpa using ht.pow (k+1)
    have hpos : 1 ≤ p := (Nat.prime_of_mem_primeFactors mem).one_le
    have hdiv : 24 ∣ p ^ (u.factorization p + 1) - 1 := by
      have := Nat.modEq_iff_dvd' (n := 24) (one_le_pow₀ hpos (n := u.factorization p + 1))
      exact this.mp hpow.symm
    have eq : A p * B p = p ^ (u.factorization p - 1) * (p ^ (u.factorization p + 1) - 1) := by
      rw [← geom_sum_mul_of_one_le hpos]
      dsimp [A,B]; ac_rfl
    rw [eq]
    exact dvd_mul_of_dvd_right hdiv _
  have hprod : 24 ^ S.card ∣ ∏ p ∈ S, A p * B p := by
    rw [← prod_const]; apply prod_dvd_prod_of_dvd; exact hp
  apply dvd_trans hprod
  rw [Nat.totient_eq_prod_factorization hn, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [Nat.mul_one]
  change (∏ p ∈ S, A p * B p) ∣ (∏ p ∈ u.primeFactors, A p) * ∏ p ∈ u.primeFactors, B p
  rw [← prod_mul_distrib]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da5ae3526968841b473df86eb083fc3fa60c1684/reductions/oeis-a076481.R1.lean (via LTS Wiki)
private theorem a076481_three_dvd_sigma_of_mod_two (n : ℕ) (htwo : n % 3 = 2) :
    3 ∣ ArithmeticFunction.sigma 1 n := by
  have residues (x y : ℕ) (hx : x < 3) (hy : y < 3) (hxy : (x * y) % 3 = 2) :
      (x + y) % 3 = 0 := by
    interval_cases x <;> interval_cases y <;> norm_num at *
  have hAdd (d : ℕ) (hd : d ∈ n.divisors) : 3 ∣ d + n / d := by
    have hDiv := (Nat.mem_divisors.mp hd).1
    have hProd : ((d % 3) * ((n / d) % 3)) % 3 = 2 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hDiv, htwo]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    exact residues _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hProd
  have hSum : 3 ∣ ∑ d ∈ n.divisors, (d + n / d) := Finset.dvd_sum hAdd
  have hSwap : (∑ d ∈ n.divisors, n / d) = ∑ d ∈ n.divisors, d :=
    Nat.sum_div_divisors n id
  rw [Finset.sum_add_distrib, hSwap, ← ArithmeticFunction.sigma_one_apply] at hSum
  omega

theorem leftResidue {u : ℕ} (h3 : ¬ 3 ∣ u) (jump : σ 1 (u+6) = σ 1 u + 4) :
    u % 3 = 1 := by
  by_contra hn
  have ht : u % 3 = 2 := by omega
  have a := a076481_three_dvd_sigma_of_mod_two u ht
  have b := a076481_three_dvd_sigma_of_mod_two (u+6) (by omega)
  omega

theorem cubeFilter {u r s : ℕ} (ou : Odd u) (nu : ¬3 ∣ u)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (shape : u+6 = r^2*s)
    (hφ : (u+6).totient = u.totient+12) (hσ : σ 1 (u+6) = σ 1 u+4)
    (hcard : 3 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card) :
    s % 3 = 1 ∧ r % 3 = 2 ∧
    r * (r-1) * (s-1) % 27 = 12 ∧
    512 ∣ (r*(r-1)*(s-1)-12) * ((1+r+r^2)*(1+s)-4) := by
  have ru := leftResidue nu hσ
  have co := ((Nat.coprime_primes hr hs).2 hrs).pow_left 2
  rw [shape, Nat.totient_mul co, Nat.totient_prime_pow_succ hr 1,
    Nat.totient_prime hs, pow_one] at hφ
  rw [shape, isMultiplicative_sigma.map_mul_of_coprime co, sigma_one_apply_prime_pow hr] at hσ
  have sg : σ 1 s = 1+s := by
    simpa [sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hs)
  rw [sg] at hσ
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at hσ
  have dv : 13824 ∣ u.totient * σ 1 u := (pow_dvd_pow 24 hcard).trans (joint ou nu)
  have zpair : ((u.totient : ZMod 27) * (σ 1 u : ℕ)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact dvd_trans (by decide : 27 ∣ 13824) dv
  have cφ := congrArg (fun a : ℕ => (a : ZMod 27)) hφ
  have cσ := congrArg (fun a : ℕ => (a : ZMod 27)) hσ
  have cr := congrArg (fun a : ℕ => (a : ZMod 27)) shape
  push_cast [Nat.cast_sub hr.one_le, Nat.cast_sub hs.one_le] at cφ cσ cr
  have mask : ∀ x y : ZMod 27, (x^2*y).val % 3 = 1 →
      (x*(x-1)*(y-1)-12)*((1+x+x^2)*(1+y)-4)=0 →
      y.val % 3 = 1 ∧ x.val % 3 = 2 ∧ x*(x-1)*(y-1) = 12 := by decide
  have a := mask (r : ZMod 27) (s : ZMod 27)
    (by rw [← cr, ← Nat.cast_ofNat (R := ZMod 27) (n := 6), ← Nat.cast_add]; change (u+6)%27%3 = 1; omega)
    (by rw [cφ,cσ]; simpa using zpair)
  have classes : s%27%3 = 1 ∧ r%27%3=2 := ⟨a.1,a.2.1⟩
  have eq27 : ((r * (r-1)*(s-1) : ℕ) : ZMod 27) = 12 := by
    push_cast [Nat.cast_sub hr.one_le, Nat.cast_sub hs.one_le]; exact a.2.2
  refine ⟨by omega, by omega, congrArg ZMod.val eq27, ?_⟩
  rw [hφ,hσ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact dvd_trans (by decide : 512 ∣ 13824) dv
end SixResidues

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355576 (@para1lel)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/248199 (@kumagi)
-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4577
-- (@ali-hamdan-007, elementary excess inequality and arithmetic framework)
-- Related: https://github.com/lefttosolve2/open-math-agents/pull/355206
-- (earlier symmetric-jump calculation by @para1lel, including the Cauchy estimate)

namespace EvenCubic

variable {p q m r s v : ℕ}

lemma Pair.nonzero (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) : m ≠ 0 := by have := Nat.odd_iff.mp h.2.2.2.2.2.2.2.1;omega

lemma Pair.defect (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    (m:ℤ)-m.totient=(p:ℤ)*(p+q-1)+6 := by
  have ht := h.2.2.2.2.2.2.2.2.2.2.2.1
  zify [show 1≤p+q by have := h.1.pos;omega] at ht
  linarith

lemma Pair.excess (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    (σ 1 m:ℤ)+m.totient-2*m=(q:ℤ)+2*p-3 := by
  have ht := h.2.2.2.2.2.2.2.2.2.2.2.2
  zify at ht
  linarith

lemma Pair.gap (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) : (m:ℤ)+6=(p:ℤ)^2*q := by exact_mod_cast h.2.2.2.2.2.2.2.2.2.2.1

/-- The elementary excess estimate, following @ali-hamdan-007, R2, lemma
`A056777Closure.le_sigma_add_totient`. -/
lemma excess_nonneg (n : ℕ) : 2*n ≤ σ 1 n+n.totient := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      rw [sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp k,
        Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      have he : p^k*(p-1)+p^k=p^k*p := by
        conv_lhs => rhs; rw [← mul_one (p^k)]
        rw [← Nat.mul_add, Nat.sub_add_cancel (show 1≤p by exact hp.pos)]
      omega
  | coprime a b _ _ hc iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc]
    have hprod := Nat.mul_le_mul iha ihb
    have hdiff := mul_nonneg
      (show 0 ≤ (σ 1 a : ℤ) - a.totient by have := Nat.totient_le a; omega)
      (show 0 ≤ (σ 1 b : ℤ) - b.totient by have := Nat.totient_le b; omega)
    zify at hprod ⊢
    linarith

lemma t_lower {n : ℕ} (hr : r.Prime) (hd : r∣n) :
    n ≤ r*(n-n.totient) := by
  obtain ⟨v,rfl⟩ := hd
  have aux : (r*v).totient + v ≤ r*v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases hv : v = 0
      · simp [hv]
      by_cases hd : r ∣ v
      · obtain ⟨a,rfl⟩ := hd
        have ha : 0 < a := by by_contra! ht;simp [show a=0 by omega] at hv
        rw [Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right _ _),← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (ih a (by nlinarith [hr.two_le]))
      rw [Nat.totient_mul_of_prime_of_not_dvd hr hd]
      have hf := Nat.mul_le_mul_left (r-1) (Nat.totient_le v)
      zify [hr.pos] at hf ⊢
      linarith
  exact Nat.mul_le_mul_left r (by omega)

lemma u_lower {n : ℕ} (hn : n≠0) (hr : r.Prime) (hs : s.Prime) (hrs : r≠s)
    (hdr : r ∣ n) (hds : s ∣ n) :
    2*(n:ℤ) ≤ (r:ℤ)*s*((σ 1 n:ℤ)+n.totient-2*n) := by
  obtain ⟨k,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn r hr.ne_one
  cases k with
  | zero => simp at hdr; contradiction
  | succ k =>
    have hc := (hr.coprime_iff_not_dvd.mpr hv).pow_left (k+1)
    have hsd := hs.dvd_mul.mp hds |>.resolve_left (fun hh =>
      hrs ((Nat.dvd_prime hr).mp (hs.dvd_of_dvd_pow hh) |>.resolve_left hs.ne_one).symm)
    have ht := t_lower hs hsd
    have hu := excess_nonneg v
    have hx : r^(k+1)+r^k ≤ σ 1 (r^(k+1)) := by
      rw [sigma_one_apply_prime_pow hr,Finset.sum_range_succ,Finset.sum_range_succ]
      omega
    have hh' := Nat.mul_le_mul_left (r^(k+1)+r^k) hu
    have hh'' := Nat.mul_le_mul_right (σ 1 v) hx
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.totient_mul hc,
      Nat.totient_prime_pow_succ hr k]
    zify [Nat.totient_le v] at ht hh' hh''
    push_cast [hr.pos,pow_succ] at hh' hh'' ⊢
    linarith only [mul_le_mul_of_nonneg_left ht (show 0≤2*(r:ℤ)^k*r by positivity),
      mul_le_mul_of_nonneg_left hh' (show 0≤(r:ℤ)*s by positivity),
      mul_le_mul_of_nonneg_left hh'' (show 0≤(r:ℤ)*s by positivity)]

lemma Pair.mod3 (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) : m%3=1 := by
  have hp := h.2.2.2.2.2.1
  have hq := h.2.2.2.2.2.2.1
  have he := congrArg (· % 3) h.2.2.2.2.2.2.2.2.2.2.1
  rw [Nat.mul_mod, Nat.pow_mod, show p%3=2 by omega, hq] at he
  omega

lemma Pair.no_triple (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : m ≠ a*b*c := by
  intro he
  have h3 := (Pair.mod3 h)
  have hσ := h.2.2.2.2.2.2.2.2.1
  have H : ∀ x, Nat.Prime x → σ 1 x=x+1 := fun x hx => by
    simpa using sigma_one_apply_prime_pow (i:=1) hx
  have hcop := ((Nat.coprime_primes ha hc).mpr hac).mul_left
    ((Nat.coprime_primes hb hc).mpr hbc)
  rw [he,isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes ha hb).mpr hab),
    H _ ha,H _ hb,H _ hc] at hσ
  have ht : ∀ t : ℕ, t ∣ a*b*c → t+1 ∣ (a+1)*(b+1)*(c+1) → t%3=1 := by
    intro t ht ht'
    rw [he] at h3
    have hn : ¬3∣t := fun h => by have := h.trans ht;omega
    have hn' : ¬3∣t+1 := fun h => by have := h.trans ht';omega
    omega
  have ha' := ht a (by exact (dvd_mul_right _ _).trans (dvd_mul_right _ _))
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hb' := ht b ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hc' := ht c (dvd_mul_left _ _) (dvd_mul_left _ _)
  rw [Nat.mul_mod,Nat.mul_mod (a+1),show (a+1)%3=2 by omega,show (b+1)%3=2 by omega,
    show (c+1)%3=2 by omega] at hσ
  norm_num at hσ

lemma Pair.two_small (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    ∃ a b, Nat.Prime a ∧ Nat.Prime b ∧ a ≠ b ∧ a ∣ m ∧ b ∣ m ∧ (a*b)^2 ≤ m := by
  have hk := h.2.2.2.2.2.2.2.2.2.1.trans (Finset.card_filter_le _ _)
  have h1 : m ≠ 1 := by rintro rfl; simp at hk
  let a := m.minFac
  have ha : Nat.Prime a := Nat.minFac_prime h1
  have had : a ∣ m := Nat.minFac_dvd m
  have hm : a∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨ha,had,(Pair.nonzero h)⟩
  have hh := Finset.card_erase_add_one hm
  obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp (show 1 < (m.primeFactors.erase a).card by omega)
  obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca,hc⟩ := Finset.mem_erase.mp hc
  obtain ⟨hbp,hbd,_⟩ := Nat.mem_primeFactors.mp hb
  obtain ⟨hcp,hcd,_⟩ := Nat.mem_primeFactors.mp hc
  have habd := ((Nat.coprime_primes ha hbp).mpr hba.symm).mul_dvd_of_dvd_of_dvd had hbd
  have habc := ((Nat.coprime_primes ha hcp).mpr hca.symm).mul_left
    ((Nat.coprime_primes hbp hcp).mpr hbc)
  obtain ⟨t,ht⟩ := habc.mul_dvd_of_dvd_of_dvd habd hcd
  have ht0 : 0<t := by by_contra! h';exact (Pair.nonzero h) (by simp [ht,show t=0 by omega])
  have ht1 : t≠1 := by
    rintro rfl
    exact (Pair.no_triple h) ha hbp hcp hba.symm hca.symm hbc (by simpa using ht)
  have hat : a ≤ t := Nat.minFac_le_of_dvd (by omega) (by rw [ht];exact dvd_mul_left _ _)
  rcases le_total b c with h'|h'
  · refine ⟨a,b,ha,hbp,hba.symm,had,hbd,?_⟩
    calc (a*b)^2 = a*b*(a*b) := pow_two _
         _ ≤ a*b*(t*c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hat h')
         _ = m := by rw [ht];ring
  · refine ⟨a,c,ha,hcp,hca.symm,had,hcd,?_⟩
    calc (a*c)^2 = a*c*(a*c) := pow_two _
         _ ≤ a*c*(t*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hat h')
         _ = m := by rw [ht];ring

lemma Pair.growth (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) : 3*p^2 ≤ q := by
  obtain ⟨a,b,ha,hb,hab,hda,hdb,hab2⟩ := (Pair.two_small h)
  have hh := u_lower (Pair.nonzero h) ha hb hab hda hdb
  rw [(Pair.excess h)] at hh
  zify at hab2
  have hm : (0:ℤ)< m := by have := (Pair.nonzero h);omega
  have hs : 4*(m:ℤ) ≤ ((q:ℤ)+2*p-3)^2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,
      mul_le_mul_of_nonneg_right hab2 (sq_nonneg ((q:ℤ)+2*p-3))]
  have hp : (11:ℤ) ≤ p := by exact_mod_cast h.2.2.2.1
  have hq : (11:ℤ) ≤ q := by exact_mod_cast h.2.2.2.2.1
  zify
  by_contra! h'
  have h1 := mul_le_mul_of_nonneg_right h'.le (show (0:ℤ) ≤ q by omega)
  have h2 := mul_le_mul_of_nonneg_right hp (show 0≤(p:ℤ)*q by positivity)
  have h3 := mul_le_mul_of_nonneg_right hq (sq_nonneg (p:ℤ))
  linarith only [(Pair.gap h),hs,h1,h2,h3,hp,hq,show (0:ℤ)≤(p:ℤ)^2*q by positivity]

lemma strip_sf {v : ℕ} (h : Squarefree (r*v)) (hr : r.Prime) :
    Squarefree v ∧ r.Coprime v := by
  refine ⟨h.squarefree_of_dvd (dvd_mul_left _ _),hr.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  exact Nat.squarefree_iff_prime_squarefree.mp h _ hr (Nat.mul_dvd_mul_left r hd)

/-- An integral form of Cauchy for the cototient, and an upper bound on
the product defect in terms of the smallest prime factor. -/
lemma moments_step (n s f x a k : ℤ)
    (hf : 0 ≤ f) (hf' : f ≤ n) (hs : n ≤ s) (hx : 0 ≤ x) (ha : a ≤ x)
    (hk : 0 ≤ k) (h1 : (n-f)^2 ≤ k*(n^2-s*f)) (h2 : a*(n^2-s*f) ≤ n*(s-n))
    (h3 : 0 ≤ n^2-s*f) :
    (x*n-(x-1)*f)^2 ≤ (k+1)*((x*n)^2-(x+1)*s*((x-1)*f)) ∧
    a*((x*n)^2-(x+1)*s*((x-1)*f)) ≤ (x*n)*((x+1)*s-x*n) := by
  have hn := hf.trans hf'
  have hsp := hn.trans hs
  constructor
  · have H : f^2 ≤ s*f := by nlinarith
    rcases eq_or_lt_of_le hk with he|h
    · subst k
      have he' : n=f := by nlinarith
      suffices x^2*(n^2-s*f) ≥ 0 by rw [he'] at *; linarith
      exact mul_nonneg (sq_nonneg _) h3
    apply le_of_mul_le_mul_left _ h
    have H1 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (k+1)*x^2 by positivity)
    have H2 := mul_le_mul_of_nonneg_left H
      (show 0 ≤ k*(k+1) by positivity)
    linarith only [H1,H2,sq_nonneg (x*(n-f)-k*f)]
  · have H1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
    have H2 := mul_le_mul_of_nonneg_right ha (mul_nonneg hsp hf)
    have H3 := mul_le_mul_of_nonneg_left hf' (mul_nonneg hx hsp)
    linarith only [H1,H2,H3]

lemma sf_moments {a n : ℕ} (hs : Squarefree n)
    (ha : ∀ t, Nat.Prime t → t ∣ n → a ≤ t) :
    ((n:ℤ)-n.totient)^2 ≤ (n.primeFactorsList.length:ℤ)*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) ∧
    (a:ℤ)*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) ≤ (n:ℤ)*((σ 1 n:ℤ)-n) ∧
    0 ≤ (n:ℤ)^2-(σ 1 n:ℤ)*n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n=1
    · simp [he]
    have hn := hs.ne_zero
    obtain ⟨x,hx,v,rfl⟩ := Nat.exists_prime_and_dvd he
    have hv : 0<v := by by_contra! h; simp [show v=0 by omega] at hn
    obtain ⟨hvs,hc⟩ := strip_sf hs hx
    have hi := ih v (by nlinarith [hx.two_le]) hvs (fun t ht hd => ha t ht
      (hd.trans (dvd_mul_left _ _)))
    have hc' := (Nat.perm_primeFactorsList_mul hx.ne_zero hv.ne').length_eq
    rw [primeFactorsList_prime hx,List.length_append,List.length_singleton,add_comm] at hc'
    have hsig : σ 1 x=x+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hx
    rw [hc', Nat.totient_mul hc, Nat.totient_prime hx,
      isMultiplicative_sigma.map_mul_of_coprime hc, hsig]
    push_cast [hx.pos]
    have hw := Nat.totient_le v
    have hu := excess_nonneg v
    have h := moments_step v (σ 1 v) v.totient x a v.primeFactorsList.length (by positivity)
      (by omega) (by omega) (by positivity) (by exact_mod_cast ha x hx (dvd_mul_right _ _))
      (by positivity) hi.1 hi.2.1 hi.2.2
    refine ⟨h.1,h.2,?_⟩
    linarith only [mul_nonneg (sq_nonneg (x:ℤ)) hi.2.2,
      show (0:ℤ)≤(σ 1 v:ℤ)*v.totient by positivity]

lemma sf_products (hs : Squarefree m) :
    m.totient=(∏ x ∈ m.primeFactors, (x-1)) ∧ σ 1 m=∏ x ∈ m.primeFactors, (x+1) := by
  have he (x : ℕ) (hx : x ∈ m.primeFactors) : m.factorization x=1 := by
    have ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hx
    have := hp.factorization_pos_of_dvd hn hd
    have := hs.natFactorization_le_one x
    omega
  rw [Nat.totient_eq_prod_factorization hs.ne_zero, Finsupp.prod, Nat.support_factorization,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hs.ne_zero]
  constructor
  · apply Finset.prod_congr rfl
    intro x hx
    simp [he x hx]
  · apply Finset.prod_congr rfl
    intro x hx
    simp [he x hx, Finset.sum_range_succ, add_comm]

lemma sf_two {v : ℕ} (hs : Squarefree v) (ho : Odd v) :
    2^v.primeFactorsList.length ∣ v.totient ∧ 2^v.primeFactorsList.length ∣ σ 1 v := by
  have he : ∀ x∈v.primeFactors, x%2=1 := by
    intro x hx
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hx
    exact hp.mod_two_eq_one_iff_ne_two.mpr (by rintro rfl;have := Nat.odd_iff.mp ho;omega)
  rw [← List.toFinset_card_of_nodup hs.nodup_primeFactorsList, Nat.toFinset_factors,
    (sf_products hs).1,(sf_products hs).2, ← Finset.prod_const]
  constructor <;> apply Finset.prod_dvd_prod_of_dvd <;> intro x hx <;> have := he x hx <;> omega

lemma split_square {n : ℕ} (hn : n ≠ 0) (hr : r.Prime) (hd : r^2 ∣ n) :
    ∃ k v, ¬ r ∣ v ∧ n = r^(k+2)*v := by
  obtain ⟨a,ha⟩ := hd
  have ha0 : a ≠ 0 := by rintro rfl; simp [ha] at hn
  obtain ⟨k,v,hv,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0 r hr.ne_one
  exact ⟨k,v,hv,by rw [ha,hk,pow_add];ring⟩

lemma Pair.chi (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    (m:ℤ)^2 - (σ 1 m:ℤ)*m.totient =
      (p:ℤ)^4 + 4*p^2*q + 8*p^2 + p*q^2 + 8*p*q + 15*p + 12*q := by
  rw [show (σ 1 m:ℤ)=m+(p:ℤ)^2+(p+1)*(q+1)+2 by linarith only [(Pair.excess h),(Pair.defect h)],
    show (m.totient:ℤ)=m-(p:ℤ)*(p+q-1)-6 by linarith only [(Pair.defect h)],
    show (m:ℤ)=(p:ℤ)^2*q-6 by linarith only [(Pair.gap h)]]
  ring

lemma Pair.strict_chi (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    ((p:ℤ)-1)*((m:ℤ)^2-(σ 1 m:ℤ)*m.totient) < ((m:ℤ)-m.totient)^2 := by
  have hp : (11:ℤ)≤p := by exact_mod_cast h.2.2.2.1
  have hq : 3*(p:ℤ)^2≤q := by exact_mod_cast (Pair.growth h)
  have hq' : (363:ℤ)≤q := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hq (show (0:ℤ)≤(p:ℤ)*q by positivity)
  have h2 := mul_le_mul_of_nonneg_right hq (show (0:ℤ)≤(p:ℤ)^3 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hp (show (0:ℤ)≤(p:ℤ)^2*q by positivity)
  have h4 := mul_le_mul_of_nonneg_right hq' (show (0:ℤ)≤(p:ℤ)^3 by positivity)
  rw [(Pair.chi h),(Pair.defect h)]
  linarith only [h1,h2,h3,h4,hp,hq',sq_nonneg (p:ℤ),show (0:ℤ)≤(p:ℤ)^4 by positivity,
    show (0:ℤ)≤(p:ℤ)*q by positivity,show (0:ℤ)≤(p:ℤ)^3*q by positivity]

lemma Pair.count (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {d : ℕ} (ht : d ∣ m.totient) (hs : d ∣ σ 1 m) :
    d ∣ 2*p^4+8*p^2+14*p+12 := by
  have hd : (d:ℤ) ∣ (p:ℤ)*(p-1)*(σ 1 m:ℤ)-(p^2+p+1)*m.totient :=
    dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hs : (d:ℤ) ∣ σ 1 m) _)
      (dvd_mul_of_dvd_right (by exact_mod_cast ht : (d:ℤ) ∣ m.totient) _)
  rw [show (σ 1 m:ℤ)=m+(p:ℤ)^2+(p+1)*(q+1)+2 by linarith only [(Pair.excess h),(Pair.defect h)],
    show (m.totient:ℤ)=m-(p:ℤ)*(p+q-1)-6 by linarith only [(Pair.defect h)],
    show (m:ℤ)=(p:ℤ)^2*q-6 by linarith only [(Pair.gap h)]] at hd
  zify
  convert hd using 1
  ring

lemma count_bound {p k : ℕ} (hp : 11≤p) (hd : 2^k ∣ 2*p^4+8*p^2+14*p+12) :
    2^k < 3*p^4 := by
  have hh := Nat.le_of_dvd (by positivity) hd
  nlinarith [Nat.mul_le_mul_right (p^2) (show 121 ≤ p^2 by nlinarith)]

lemma Pair.divisor (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {d : ℕ} (hm : d ∣ m) (ht : d ∣ m.totient) :
    d ∣ p^2*(p-1)+6*p+6 := by
  have hd : (d:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
  have hf : (d:ℤ) ∣ (m.totient:ℤ) := by exact_mod_cast ht
  have he : (p:ℤ)^2*(p-1)+6*p+6 = p*((m:ℤ)-m.totient)-m := by
    linarith only [(Pair.gap h),congrArg (fun z : ℤ => (p:ℤ)*z) (Pair.defect h)]
  zify [h.1.pos]
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hd hf) _) hd

lemma Pair.cap (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {d : ℕ} (hm : d ∣ m) (ht : d ∣ m.totient) : d < p^3 := by
  have hh := Nat.le_of_dvd (by positivity) ((Pair.divisor h) hm ht)
  have hp := h.2.2.2.1
  zify [h.1.pos] at hh ⊢
  zify at hp
  nlinarith

lemma Pair.prime_big (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (hd : r∣m) :
    p+2 ≤ r := by
  have ho := Nat.odd_iff.mp h.2.2.2.2.2.2.2.1
  have hro := hr.eq_two_or_odd.resolve_left (by rintro rfl;omega)
  have hn : r≠p := by
    rintro rfl
    have ha : r ∣ m+6 := h.2.2.2.2.2.2.2.2.2.2.1.symm ▸ ((dvd_pow_self r (by decide : 2≠0)).trans (dvd_mul_right _ _))
    have hb := (Nat.dvd_add_iff_right hd).mpr ha
    exact (by have := h.2.2.2.1;omega : ¬r ≤ 6) (Nat.le_of_dvd (by decide : 0<6) hb)
  have hx := t_lower hr hd
  have hφ := Nat.totient_le m
  have hp := h.2.2.2.1
  have hu := h.2.2.2.2.2.1
  by_contra! hh
  have hh' : (r:ℤ) ≤ (p:ℤ)-2 := by omega
  zify [hφ] at hx
  rw [(Pair.defect h)] at hx
  have ht := hx.trans (mul_le_mul_of_nonneg_right hh' (by
    have : 0≤(p:ℤ)+q-1 := by omega
    positivity))
  have hq : 3*(p:ℤ)^2≤q := by exact_mod_cast (Pair.growth h)
  linarith only [(Pair.gap h),ht,mul_le_mul_of_nonneg_left hq (show 0≤(p:ℤ) by positivity),
    show (8:ℤ)*(p:ℤ) ≤ (p:ℤ)^2 by zify at hp;nlinarith,
    show (0:ℤ) ≤ (p:ℤ)^3 by positivity,show (0:ℤ) ≤ (p:ℤ)^2 by positivity]

lemma split_repeat {n : ℕ} (hn : ¬ Squarefree n) :
    ∃ r b : ℕ, r.Prime ∧ r ∣ b ∧ n=r*b := by
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨r,hr,u,rfl⟩ := hn
  exact ⟨r,r*u,hr,dvd_mul_right _ _,mul_assoc _ _ _⟩

lemma square_dvd {b : ℕ} (hd : r ∣ b) : r^2 ∣ r*b := by
  rw [pow_two]
  exact Nat.mul_dvd_mul_left r hd

lemma Pair.square_gt (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (hd : r^2 ∣ m) : p+2 ≤ r :=
  (Pair.prime_big h) hr ((dvd_pow_self r (by decide : 2≠0)).trans hd)

lemma Pair.squarefree_remainder {s c : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime)
    (hs : s.Prime) (hrd : r ∣ s*c) (hsd : s ∣ c) (he : m=r*(s*c)) :
    Squarefree c := by
  by_contra hh
  obtain ⟨t,u,ht,hd,hu⟩ := split_repeat hh
  have hv : r*s*t ∣ m := by
    rw [he,hu,←mul_assoc,←mul_assoc]
    exact dvd_mul_right _ _
  have ht' : r*s*t ∣ m.totient := by
    rw [he, Nat.totient_mul_of_prime_of_dvd hr hrd, Nat.totient_mul_of_prime_of_dvd hs hsd, hu,
      Nat.totient_mul_of_prime_of_dvd ht hd, ← mul_assoc, ← mul_assoc]
    exact dvd_mul_right _ _
  have h1 := (Pair.cap h) hv ht'
  have h2 := (Pair.square_gt h) hr (by rw [he]; exact square_dvd hrd)
  have h3 := (Pair.square_gt h) hs (by rw [he]; exact (square_dvd hsd).trans (dvd_mul_left _ _))
  have h4 := (Pair.square_gt h) ht (by
    rw [he,hu]
    exact (square_dvd hd).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
  have h5 : p^3 ≤ r*s*t := by
    rw [show p^3=p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  omega

lemma Pair.classify (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    Squarefree m ∨
    (∃ r v : ℕ, r.Prime ∧ p+2 ≤ r ∧ m = r^2*v ∧ Squarefree v ∧ r.Coprime v) ∨
    (∃ r v : ℕ, r.Prime ∧ p+2 ≤ r ∧ m = r^3*v ∧ Squarefree v ∧ r.Coprime v) ∨
    (∃ r s v : ℕ, r.Prime ∧ s.Prime ∧ p+2 ≤ r ∧ p+2 ≤ s ∧ r ≠ s ∧
      m=r^2*s^2*v ∧ Squarefree v ∧ (r*s).Coprime v) := by
  by_cases hm : Squarefree m
  · exact Or.inl hm
  right
  obtain ⟨r,b,hr,hb,he⟩ := split_repeat hm
  have hr' := (Pair.square_gt h) hr (by rw [he]; exact square_dvd hb)
  by_cases hbf : Squarefree b
  · obtain ⟨v,rfl⟩ := hb
    exact Or.inl ⟨r,v,hr,hr',by rw [he,pow_two,mul_assoc],strip_sf hbf hr⟩
  right
  obtain ⟨s,c,hs,hc,rfl⟩ := split_repeat hbf
  have hsf := (Pair.squarefree_remainder h) hr hs hb hc he
  have hs' := (Pair.square_gt h) hs (by rw [he]; exact (square_dvd hc).trans (dvd_mul_left _ _))
  by_cases hrs : r=s
  · subst s
    obtain ⟨v,rfl⟩ := hc
    exact Or.inl ⟨r,v,hr,hr',by rw [he];ring,strip_sf hsf hr⟩
  right
  have hrc := hr.dvd_mul.mp hb |>.resolve_left (fun hd =>
    hrs ((Nat.dvd_prime hs).mp hd |>.resolve_left hr.ne_one))
  have hd := (Nat.coprime_primes hr hs).mpr hrs
  obtain ⟨v,rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hd hrc hc
  rw [mul_assoc] at hsf
  obtain ⟨h',h''⟩ := strip_sf hsf hr
  obtain ⟨hv,hsv⟩ := strip_sf h' hs
  exact ⟨r,s,v,hr,hs,hr',hs',hrs,by rw [he];ring,hv,
    Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_right.mp h'').2,hsv⟩⟩

lemma grows {n : ℕ} (hn : 131≤n) : 81*n^16 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 131*(k+1)≤132*k := by omega
    have h2 := Nat.pow_le_pow_left h1 16
    rw [mul_pow,mul_pow] at h2
    rw [pow_succ 2 k]
    norm_num at h2
    omega

lemma few {p k : ℕ} (hp : 11 ≤ p) (hp' : p%12=11)
    (hd : 2^k ∣ 2*p^4+8*p^2+14*p+12) :
    4*k < p ∨ p=11 ∧ k≤4 := by
  by_cases hl : 131≤p
  · left
    have h1 := Nat.pow_lt_pow_left (count_bound hp hd) (by decide : 4≠0)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm k] at h1
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h1.trans (grows hl))
  rcases (show p=11 ∨ p=23 ∨ p=35 ∨ p=47 ∨ p=59 ∨ p=71 ∨ p=83 ∨ p=95 ∨ p=107 ∨
      p=119 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right
    refine ⟨rfl,?_⟩
    by_contra! hh
    have hH := (pow_dvd_pow 2 (show 5≤k from hh)).trans hd
    norm_num at hH
  all_goals
    left
    by_contra! hh
    have hx : ∀ a, a ≤ k → 2^a ∣ _ := fun a ha => (pow_dvd_pow 2 ha).trans hd
    first
    | (have H := hx 5 (by omega);norm_num at H;done)
    | (have H := hx 6 (by omega);norm_num at H;done)
    | (have H := hx 11 (by omega);norm_num at H)

lemma Pair.no_sf (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) : ¬ Squarefree m := by
  intro hs
  obtain ⟨h1,h2⟩ := sf_two hs h.2.2.2.2.2.2.2.1
  have hk := few h.2.2.2.1 h.2.2.2.2.2.1 ((Pair.count h) h1 h2)
  obtain ⟨h3,_,h4⟩ := sf_moments (a:=0) hs (by intros;omega)
  have hle : (m.primeFactorsList.length:ℤ)≤(p:ℤ)-1 := by omega
  exact (not_le_of_gt (Pair.strict_chi h)) (h3.trans (mul_le_mul_of_nonneg_right hle h4))

lemma Pair.strict_defect (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    (m:ℤ)<(p:ℤ)*((m:ℤ)-m.totient) := by
  have hp : (11:ℤ)≤p := by exact_mod_cast h.2.2.2.1
  rw [(Pair.defect h)]
  linarith only [(Pair.gap h),hp,show (0:ℤ)≤(p:ℤ)^2*(p-1) by
    have : (0:ℤ)≤p-1 := by omega
    positivity]

lemma slope (p r c v D Z k : ℤ) (hp : 1<p) (hr : p<r) (hc : r≤c)
    (hv : 0<v) (hk : 0<k)
    (h0 : r*v < p*(v+(r-1)*D))
    (h1 : (p-1)*(v^2+(c*r^2-1)*Z) < c*(v+(r-1)*D)^2)
    (h2 : D^2≤k*Z) :
    (p-1)*(c*r^2-1)*(r-p)^2 < k*(c*r^2-(p-1)*p^2)*(r-1)^2 := by
  have hp1 : 0<p-1 := by omega
  have hp' : 0<p := by omega
  have hr' : 1<r := by omega
  have hc' : 1<c := by omega
  have hd : 0 < p*((r-1)*D)-(r-p)*v := by linarith
  have hD : 0 < D := by
    by_contra! hh
    linarith only [h0, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p*(r-1) by
      exact mul_nonneg hp'.le (by omega)) hh, mul_lt_mul_of_pos_right hr hv]
  have hcz : 0<c*r^2-1 := by nlinarith [show 1<r^2 by nlinarith]
  have he : 0 < c*(r+(r-p))-(p-1)*p := by nlinarith
  have h3 := mul_pos hd (show 0 < (c*(r+(r-p))-(p-1)*p)*((r-1)*D)+(r-p)*(c-(p-1))*v by
    have : 0 < r-1 := by omega
    have : 0 < c-(p-1) := by omega
    have : 0 < r-p := by omega
    positivity)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  have h4 := mul_lt_mul_of_pos_left h1 (show 0 < k*(r-p)^2 by
    have : 0<r-p := by omega
    positivity)
  linarith only [h4,mul_pos hk h3,mul_le_mul_of_nonneg_left h2
    (show 0≤(p-1)*(c*r^2-1)*(r-p)^2 by positivity)]

set_option maxHeartbeats 600000 in
lemma Pair.slope_bound {v c : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p)
    (hr : p<r) (hc : r≤c) (hv : 1<v) (hs : Squarefree v)
    (he : m=c*r*v)
    (hf : m.totient=c*(r-1)*v.totient)
    (hu : σ 1 m*m.totient+c*(σ 1 v*v.totient)=(c*r)^2*(σ 1 v*v.totient)) :
    ((p:ℤ)-1)*(c*r^2-1)*(r-p)^2 <
      (v.primeFactorsList.length:ℤ)*(c*r^2-(p-1)*p^2)*(r-1)^2 := by
  have h0 := (Pair.strict_defect h)
  have h1 := (Pair.strict_chi h)
  have h2 := (sf_moments (a:=0) hs (by intros;omega)).1
  have hk : 0 < v.primeFactorsList.length := by
    by_contra! hh
    have h' := List.length_eq_zero_iff.mp (show v.primeFactorsList.length=0 by omega)
    have := Nat.prod_primeFactorsList hs.ne_zero
    simp [h'] at this
    omega
  have hr' : 0<r := by omega
  have hc' : (0:ℤ)<c := by omega
  zify [hr'] at he hf hu
  apply slope p r c v ((v:ℤ)-v.totient) ((v:ℤ)^2-(σ 1 v:ℤ)*v.totient)
    v.primeFactorsList.length (by exact_mod_cast h.1.one_lt) (by omega) (by omega)
    (by omega) (by omega) _ _ h2
  · rw [he,hf] at h0
    apply lt_of_mul_lt_mul_left _ hc'.le
    linarith only [h0]
  · rw [show (σ 1 m:ℤ)*m.totient=(c*r:ℤ)^2*((σ 1 v:ℤ)*v.totient)
        -c*((σ 1 v:ℤ)*v.totient) by linarith only [hu],he,hf] at h1
    apply lt_of_mul_lt_mul_left _ hc'.le
    linarith only [h1]

set_option maxHeartbeats 600000 in
lemma Pair.one_slope (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (hr' : p+2≤r)
    (he : m=r^2*v) (hs : Squarefree v) (hc : r.Coprime v) (hv : 1<v) :
    ((p:ℤ)-1)*r*(r-p)^2 < (v.primeFactorsList.length:ℤ)*(r^3-(p-1)*p^2) := by
  have hφ : m.totient=r*(r-1)*v.totient := by
    rw [he,Nat.totient_mul (hc.pow_left 2),Nat.totient_prime_pow_succ hr 1,pow_one]
  have hσ : σ 1 m=(1+r+r^2)*σ 1 v := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2),sigma_one_apply_prime_pow hr]
    simp [Finset.sum_range_succ]
  have hU : σ 1 m*m.totient+r*(σ 1 v*v.totient)=(r*r)^2*(σ 1 v*v.totient) := by
    rw [hφ,hσ]
    zify [hr.pos]
    ring
  have h1 := (Pair.slope_bound h) (by omega : p<r) (le_refl r) hv hs (by rw [he,pow_two]) hφ hU
  have hp : (0:ℤ)<p := by exact_mod_cast h.1.pos
  have hrz : (1:ℤ)<r := by omega
  have hd : ((r:ℤ)-1)^2*r ≤ (r:ℤ)*r^2-1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hd
    (show (0:ℤ)≤((p:ℤ)-1)*(r-p)^2 by
      have : (0:ℤ)≤p-1 := by omega
      positivity)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg ((r:ℤ)-1))
  linarith only [h1,h2]

set_option maxHeartbeats 600000 in
lemma Pair.cube_slope (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (hr' : p+2≤r)
    (he : m=r^3*v) (hs : Squarefree v) (hc : r.Coprime v) (hv : 1<v) :
    (p-1)*(r-p)^2 < v.primeFactorsList.length*r^2 := by
  have hφ : m.totient=r^2*(r-1)*v.totient := by
    rw [he,Nat.totient_mul (hc.pow_left 3),Nat.totient_prime_pow_succ hr 2]
  have hσ : σ 1 m=(1+r+r^2+r^3)*σ 1 v := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 3),sigma_one_apply_prime_pow hr]
    simp [Finset.sum_range_succ]
  have hU : σ 1 m*m.totient+r^2*(σ 1 v*v.totient)=(r^2*r)^2*(σ 1 v*v.totient) := by
    rw [hφ,hσ]
    zify [hr.pos]
    ring
  have h1 := (Pair.slope_bound h) (by omega : p<r) (show r≤r^2 by nlinarith [hr.one_lt])
    hv hs (by rw [he,pow_succ]) hφ hU
  have hp : (0:ℤ)<p := by exact_mod_cast h.1.pos
  have hrz : (1:ℤ)<r := by omega
  have h2 : (r:ℤ)^2*r^2-(p-1)*p^2 ≤ (r:ℤ)^2*r^2-1 := by
    have hp2 : (11:ℤ)≤p := by exact_mod_cast h.2.2.2.1
    nlinarith [show (1:ℤ)≤(p:ℤ)^2 by nlinarith]
  have h3 : ((r:ℤ)-1)^2 ≤ (r:ℤ)^2 := by nlinarith
  have h4 : 0 ≤ (r:ℤ)^2*r^2-1 := by nlinarith [show (1:ℤ)≤(r:ℤ)^2 by nlinarith]
  have h5 := mul_le_mul h2 h3 (sq_nonneg _) h4
  zify [show p≤r by omega,h.1.pos]
  push_cast at h1
  apply lt_of_mul_lt_mul_left _ h4
  linarith only [h1,mul_le_mul_of_nonneg_left h5
    (show (0:ℤ)≤v.primeFactorsList.length by positivity)]

/-- The quartic F(X)=X⁴+4X²+7X+6 has at most one odd zero modulo
each power of two. The displayed integer is a zero modulo 2^63. -/
lemma odd_long {n k : ℕ} (hp : p%12=11) (hn : n≤63) (hk : n<k)
    (hd : 2^k ∣ 2*p^4+8*p^2+14*p+12) :
    p % 2^n = 6085586333288300115 % 2^n := by
  let x : ℕ := 6085586333288300115
  let C := (p+x)*(p^2+x^2+4)+7
  have he : Odd C := by
    have h0 : 2 ∣ p+x := by unfold x;omega
    have h1 := dvd_mul_of_dvd_left h0 (p^2+x^2+4)
    unfold C
    exact Nat.odd_iff.mpr (by omega)
  have h1 : 2^n ∣ x^4+4*x^2+7*x+6 := (pow_dvd_pow 2 hn).trans
    (by unfold x; decide : 2^63 ∣ x^4+4*x^2+7*x+6)
  have h2 : 2^n ∣ p^4+4*p^2+7*p+6 := by
    have h := (pow_dvd_pow 2 (show n+1≤k from hk)).trans hd
    rw [Nat.pow_succ',show 2*p^4+8*p^2+14*p+12=2*(p^4+4*p^2+7*p+6) by ring] at h
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h
  have h3 : C*p+(x^4+4*x^2+7*x+6)=C*x+(p^4+4*p^2+7*p+6) := by unfold C;ring
  have h4 := congrArg (· % (2^n)) h3
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h1,Nat.add_zero,Nat.mod_mod,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd h2,Nat.add_zero,Nat.mod_mod] at h4
  exact Nat.ModEq.cancel_left_of_coprime (he.coprime_two_left.pow_left n)
    (show C*p ≡ C*x [MOD 2^n] from h4)

lemma odd_root {n k : ℕ} (hp : p%12=11) (hn : n≤28) (hk : n<k)
    (hd : 2^k ∣ 2*p^4+8*p^2+14*p+12) :
    p % 2^n = 228523603 % 2^n := by
  rw [odd_long hp (by omega : n≤63) hk hd]
  exact (show 6085586333288300115 ≡ 228523603 [MOD 2^28] by decide).of_dvd (pow_dvd_pow 2 hn)

/- Bounded residue check. The index i represents the gap 6i and b
is the quotient left after fixing the residue of p modulo 2^⌊6i/4⌋. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_roots :
    ∀ i : Fin 19, 1 ≤ i.val →
      let d := 6*i.val
      let a := 2^(d/4)
      let B := d^3+d^2+6*d-6
      B < 6*(66*a) ∧
        ∀ b : Fin 66, let t := 228523603%a+a*b.val
          11 ≤ t → t%12=11 → d ≤ t → t+d ∣ B → t=131 ∧ d=18 := by
  decide +kernel

lemma controls {p k r : ℕ} (hp : 11 ≤ p) (hr : p+2 ≤ r)
    (hc : 4*k < p ∨ p=11 ∧ k≤4)
    (hs : (p-1)*(r-p)^2 < k*r^2)
    (hd : r ∣ p^2*(p-1)+6*p+6) :
    r ≤ 2*p := by
  rcases hc with hc|⟨rfl,hc⟩
  · by_contra! hh
    have h1 := Nat.pow_le_pow_left (show r≤2*(r-p) by omega) 2
    rw [mul_pow] at h1
    have h2 := Nat.mul_le_mul_left k h1
    have h3 := Nat.mul_le_mul_right ((r-p)^2) (show 4*k≤p-1 by omega)
    linarith
  · have h1 : r < 33 := by
      by_contra! hh
      have h1 := Nat.pow_le_pow_left (show 2*r≤3*(r-11) by omega) 2
      have h2 := Nat.mul_le_mul_right (r^2) hc
      norm_num [mul_pow] at hs h1
      omega
    interval_cases r <;> norm_num at *

lemma close_square {p k d : ℕ} (hp : 11 ≤ p) (hd : 6 ≤ d) (hd' : d ≤ p)
    (hs : ((p:ℤ)-1)*(p+d)*d^2 < (k:ℤ)*(((p:ℤ)+d)^3-(p-1)*p^2)) :
    d < 4*k := by
  by_contra! hh
  zify at hp hd hd' hh
  have h1 : ((p:ℤ)+d)^3-(p-1)*p^2 ≤ 4*(p-1)*(p+d)*d := by
    have h2 : 0 ≤ (p:ℤ)^2-8*p := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left
      (show (p:ℤ)^2-8*p ≤ p^2+p*d-d^2-4*p-4*d by nlinarith)
      (show 0 ≤ (d:ℤ) by omega)
    nlinarith only [h3, mul_le_mul_of_nonneg_right hd h2, hp, sq_nonneg ((p:ℤ)-11)]
  have h4 : 0 ≤ (p:ℤ)-1 := by omega
  linarith only [hs,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℤ) by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ ((p:ℤ)-1)*(p+d)*d by positivity)]

lemma lift_gap {p d : ℕ} (hp : 11 ≤ p) (hd : 6 ≤ d) (hd6 : 6 ∣ d)
    (hr : (p+d).Prime) (he : p+d ∣ p^2*(p-1)+6*p+6) :
    p+d ∣ d^3+d^2+6*d-6 ∧ 6*(p+d) ≤ d^3+d^2+6*d-6 := by
  have h1 : p+d ∣ d^3+d^2+6*d-6 := by
    suffices p+d ∣ p^2*(p-1)+6*p+6+(d^3+d^2+6*d-6) from (Nat.dvd_add_iff_right he).mpr this
    zify [show 1 ≤ p by omega,show 6≤d^3+d^2+6*d by omega]
    use (p:ℤ)^2-p*d+d^2-p+d+6
    ring
  have h2 : 6 ∣ d^3+d^2+6*d-6 := by
    have ha := hd6.trans (dvd_pow_self d (by decide : 2≠0))
    have hb := hd6.trans (dvd_pow_self d (by decide : 3≠0))
    omega
  have h3 : (p+d).Coprime 6 := hr.coprime_iff_not_dvd.mpr fun h =>
    (show ¬ p+d≤6 by omega) (Nat.le_of_dvd (by decide : 0<6) h)
  exact ⟨h1,Nat.le_of_dvd (by omega) (h3.symm.mul_dvd_of_dvd_of_dvd h2 h1)⟩

lemma exp_grows {n : ℕ} (hn : 128≤n) : 48*(4*n)^12 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 128*(4*(k+1))≤129*(4*k) := by omega
    have h2 := Nat.pow_le_pow_left h1 12
    rw [mul_pow 128,mul_pow 129] at h2
    rw [pow_succ 2 k]
    norm_num at h2
    omega

lemma sieve {p d k : ℕ} (hp : 11 ≤ p) (hp' : p%12=11) (hd : 6 ≤ d)
    (hd6 : 6 ∣ d) (hdp : d ≤ p) (hdk : d < 4*k)
    (hh : 2^k ∣ 2*p^4+8*p^2+14*p+12)
    (he : p+d ∣ d^3+d^2+6*d-6) (hl : 6*(p+d) ≤ d^3+d^2+6*d-6) :
    p=131 ∧ d=18 ∧ k≤5 := by
  have hf : p ≤ 2*d^3 := by
    have h1 : d^2 ≤ d^3 := by nlinarith [show 1≤d^2 by nlinarith]
    have h2 : 6*d ≤ d^2 := by nlinarith
    omega
  have hk : k < 128 := by
    by_contra! hkd
    have h1 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdk.le 3)
    have h2 := Nat.pow_le_pow_left (hf.trans h1) 4
    rw [mul_pow 2, ← pow_mul] at h2
    have h3 := count_bound hp hh
    have h4 := exp_grows hkd
    norm_num at h2
    omega
  have hsmall : d < 112 := by
    by_contra! h
    have hu := Nat.pow_le_pow_left (show d≤512 by omega) 3
    have hu' := Nat.pow_le_pow_left (show d≤512 by omega) 2
    norm_num at hu hu'
    have h0 : p < 228523603 := by omega
    have h1 := odd_root hp' (le_refl 28) (by omega : 28<k) hh
    rw [Nat.mod_eq_of_lt (h0.trans (by decide : 228523603 < 2^28)),
      Nat.mod_eq_of_lt (by decide : 228523603 < 2^28)] at h1
    exact Nat.ne_of_lt h0 h1
  obtain ⟨i,rfl⟩ := hd6
  let d := 6*i
  let a := 2^(d/4)
  have h1 : p % a = 228523603 % a := odd_root hp' (by unfold d;omega) (by unfold d;omega) hh
  obtain ⟨hb,ht⟩ := finite_roots ⟨i,by omega⟩ (by simp;omega)
  have hlt : p < 66*a := by
    change d^3+d^2+6*d-6 < 6*(66*a) at hb
    unfold d at hb
    omega
  have ha : 0 < a := by unfold a;positivity
  have h2 : p/a < 66 := (Nat.div_lt_iff_lt_mul ha).mpr hlt
  have h3 := ht ⟨p/a,h2⟩
  dsimp only at h3
  have hx : 228523603 % (2^(6*i/4))+2^(6*i/4)*(p/2^(6*i/4))=p :=
    (congrArg (·+a*(p/a)) h1.symm).trans (Nat.mod_add_div p a)
  rw [hx] at h3
  obtain ⟨rfl,he'⟩ := h3 hp hp' hdp he
  refine ⟨rfl,he',?_⟩
  by_contra! hh'
  have := (pow_dvd_pow 2 (show 6 ≤ k from hh')).trans hh
  norm_num at this

lemma Pair.count_sf (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {a : ℕ} (he : m=a*v) (hc : a.Coprime v)
    (hs : Squarefree v) : 2^v.primeFactorsList.length ∣ 2*p^4+8*p^2+14*p+12 := by
  have ho := h.2.2.2.2.2.2.2.1
  rw [he,Nat.odd_mul] at ho
  obtain ⟨h1,h2⟩ := sf_two hs ho.2
  apply (Pair.count h)
  · rw [he,Nat.totient_mul hc]
    exact dvd_mul_of_dvd_right h1 _
  · rw [he,isMultiplicative_sigma.map_mul_of_coprime hc]
    exact dvd_mul_of_dvd_right h2 _

lemma Pair.rest {a : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (ha : a≠0) (he : m=r^a*v) :
    1 < v := by
  have hv : v≠0 := by rintro rfl; exact (Pair.nonzero h) (by simp [he])
  by_contra! hh
  have hf := h.2.2.2.2.2.2.2.2.2.1.trans (Finset.card_filter_le _ _)
  simp [he,show v=1 by omega,primeFactors_pow r ha,hr.primeFactors] at hf

lemma Pair.sq3 {a : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (he : m=r^2*a)
    (hc : r.Coprime a) (hr' : p+2 ≤ r) : 6 ∣ r-p := by
  have hp := h.2.2.2.1
  have hp' := h.2.2.2.2.2.1
  have hr2 := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hr3 : ¬ 3 ∣ r := fun hh => (show 3≠1 by decide)
    (((Nat.dvd_prime hr).mp hh).resolve_right (by omega))
  have hn : r%3≠1 := by
    intro hn
    have h1 := h.2.2.2.2.2.2.2.2.1
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2),
      sigma_one_apply_prime_pow hr] at h1
    simp [Finset.sum_range_succ,Nat.mul_mod,Nat.add_mod,Nat.pow_mod,hn] at h1
  omega

lemma Pair.no_square (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (hr' : p+2≤r)
    (he : m=r^2*v) (hs : Squarefree v) (hc : r.Coprime v) : False := by
  have hh := (Pair.count_sf h) he (hc.pow_left 2) hs
  have hv := (Pair.rest h) hr (by decide : 2≠0) he
  have hd6 := (Pair.sq3 h) hr he hc hr'
  have hu : r ∣ p^2*(p-1)+6*p+6 := by
    apply (Pair.divisor h)
    · rw [he,pow_two,mul_assoc]
      exact dvd_mul_right _ _
    · rw [he,Nat.totient_mul (hc.pow_left 2),Nat.totient_prime_pow_succ hr 1,pow_one,mul_assoc]
      exact dvd_mul_right _ _
  have h1 := (Pair.one_slope h) hr hr' he hs hc hv
  have h2 : (p-1)*(r-p)^2 < v.primeFactorsList.length*r^2 := by
    zify [show p≤r by omega,h.1.pos]
    apply lt_of_mul_lt_mul_left _ (show (0:ℤ)≤r by positivity)
    have hp : (0:ℤ)≤p-1 := by have := h.2.2.2.1;omega
    linarith only [h1,show (0:ℤ) ≤ (v.primeFactorsList.length:ℤ)*(p-1)*p^2 by positivity]
  have h3 := controls h.2.2.2.1 hr' (few h.2.2.2.1 h.2.2.2.2.2.1 hh) h2 hu
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show p≤r by omega)
  subst r
  rw [Nat.add_sub_cancel_left] at hd6
  have hd' : 6 ≤ d := by omega
  push_cast at h1
  rw [add_sub_cancel_left] at h1
  have h4 := close_square h.2.2.2.1 hd' (by omega) h1
  obtain ⟨h5,h6⟩ := lift_gap h.2.2.2.1 hd' hd6 hr hu
  obtain ⟨rfl,rfl,hk⟩ := sieve h.2.2.2.1 h.2.2.2.2.2.1 hd' hd6 (by omega) h4 hh h5 h6
  norm_num at h1
  omega

lemma large_aux {p k : ℕ} (hp : 100 < p) (hp' : p%12=11)
    (hh : 2^k ∣ 2*p^4+8*p^2+14*p+12) :
    k^3 ≤ 2*p ∧ 16*k < p := by
  have h0 : k^3 ≤ 2*p := by
    by_cases hk : 128 ≤ k
    · by_contra! ht
      have h1 : p < (4*k)^3 :=
        (by omega : p < k^3).trans_le (Nat.pow_le_pow_left (by omega) _)
      have h2 := Nat.pow_le_pow_left h1.le 4
      rw [← pow_mul] at h2
      norm_num at h2
      have h3 := count_bound (by omega : 11 ≤ p) hh
      have h4 := exp_grows hk
      omega
    have h1 : ∀ n, n < k → n ≤ 28 → p%2^n=228523603%2^n := fun _ hn hn' =>
      odd_root hp' hn' hn hh
    rcases lt_or_ge k 6 with h|h
    · have h2 := Nat.pow_le_pow_left (show k≤5 by omega) 3
      norm_num at h2
      omega
    rcases le_or_gt k 7 with ht|ht
    · have h2 := Nat.pow_le_pow_left (show k≤7 by omega) 3
      have h3 := h1 5 (by omega) (by decide)
      norm_num at h2 h3
      omega
    rcases le_or_gt k 9 with ht|ht
    · have h2 := Nat.pow_le_pow_left (show k≤9 by omega) 3
      have h3 := h1 7 (by omega) (by decide)
      norm_num at h2 h3
      omega
    rcases le_or_gt k 12 with ht|ht
    · have h2 := Nat.pow_le_pow_left (show k≤12 by omega) 3
      have h3 := h1 9 (by omega) (by decide)
      norm_num at h2 h3
      omega
    rcases le_or_gt k 24 with ht|ht
    · have h2 := Nat.pow_le_pow_left (show k≤24 by omega) 3
      have h3 := h1 12 (by omega) (by decide)
      norm_num at h2 h3
      omega
    have h2 := Nat.pow_le_pow_left (show k≤127 by omega) 3
    have h3 := h1 24 (by omega) (by decide)
    norm_num at h2 h3
    omega
  refine ⟨h0,?_⟩
  by_contra! hk
  have h1 : 49≤k^2 := by nlinarith [show 7≤k by omega]
  nlinarith [Nat.mul_le_mul_right k h1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma small_cubes :
    ∀ i : Fin 8, let x := 11+12*i.val
      ∀ j : Fin 191, x < j.val → ¬ j.val^2 ∣ x^2*(x-1)+6*x+6 := by
  decide +kernel

lemma large_cube {p r k : ℕ} (hp : 11 ≤ p) (hp' : p%12=11) (hr : p+2≤r)
    (hh : 2^k ∣ 2*p^4+8*p^2+14*p+12)
    (hs : (p-1)*(r-p)^2 < k*r^2)
    (hd : r^2 ∣ p^2*(p-1)+6*p+6) :
    100 < p ∧ k^3 ≤ 2*p ∧ 16*k < p ∧ 4*(r-p) < r := by
  have hp100 : 100 < p := by
    by_contra! h
    have h1 := controls hp hr (few hp hp' hh) hs
      ((dvd_pow_self r (by decide : 2 ≠ 0)).trans hd)
    have h2 : p = 11+12*(p/12) := by omega
    have h3 := small_cubes ⟨p/12,by omega⟩ ⟨r,by omega⟩
    dsimp only at h3
    rw [← h2] at h3
    exact h3 (by omega) hd
  obtain ⟨h1,h2⟩ := large_aux hp100 hp' hh
  refine ⟨hp100,h1,h2,?_⟩
  by_contra! h
  have h3 := Nat.pow_le_pow_left h 2
  rw [mul_pow] at h3
  linarith only [hs,Nat.mul_le_mul_left k h3,
    Nat.mul_le_mul_right ((r-p)^2) (show 16*k ≤ p-1 by omega)]

/- Three integer Newton steps give convenient witnesses for consecutive
squares. Only the final inequalities are used, without assumptions about
the accuracy of the steps. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma discr :
    ∀ i : Fin 21, let f := 4+12*i.val
      ∀ j : Fin (8*i.val+7), let g := 2+12*j.val
        let A := (f^2+g)^3+153*f^2*(2*f^2+g+153)
        let B := 5778*f*g+153*g^2
        let D := A-B
        let x := f^3+(3*g/2+153)*f
        let y := (x+D/x)/2
        let z := (y+D/y)/2
        let t := (z+D/z)/2
        let u := if t^2 ≤ D then t else t-1
        A < B ∨ u^2+B < A ∧ A < (u+1)^2+B := by
  decide +kernel
lemma cubic_residues {p d e r f u g : ℤ}
    (hp : p%12=11) (hd : d%6=2)
    (hr : r=p+d) (he : p^2*(p-1)+6*p+6=r^2*e)
    (hf : f=e-p+2*d+1) (hu : u=3*d^2+2*d+6-f*r)
    (hg : g=27*u-9*f*d-f^2-3*f) : f%12=4 ∧ g%12=2 := by
  have hr' : r%12=1 ∨ r%12=7 := by omega
  have hd' : d%12=2 ∨ d%12=8 := by omega
  have he' := congrArg (· % 12) he
  have he12 : e%12=10 := by
    rcases hr' with h1|h1 <;>
      norm_num [pow_two,Int.add_emod,Int.mul_emod,Int.sub_emod,hp,h1] at he' <;> omega
  have hf12 : f%12=4 := by omega
  refine ⟨hf12,?_⟩
  rcases hr' with h1|h1 <;> rcases hd' with h2|h2 <;>
    norm_num [hg,hu,pow_two,Int.add_emod,Int.mul_emod,Int.sub_emod,hf12,h1,h2]

lemma cubic_quadratic {r p d e f u g : ℤ} (hr : r=p+d)
    (he : p^2*(p-1)+6*p+6=r^2*e)
    (hf : f=e-p+2*d+1) (hu : u=3*d^2+2*d+6-f*r)
    (hg : g=27*u-9*f*d-f^2-3*f) :
    u*r=d^3+d^2+6*d-6 ∧
    g*(27*(3*d^2+2*d+6)-27*u-(9*f*d+f^2+3*f))=
      f*(18*d*f^2+2754*d+f^3+6*f^2-153*f-4860) ∧
    (9*d*g-f^3-f*g-153*f+3*g)^2+(5778*f*g+153*g^2)=
      (f^2+g)^3+153*f^2*(2*f^2+g+153) := by
  have h1 : u*r=d^3+d^2+6*d-6 := by
    rw [hu,hf,hr]
    rw [hr] at he
    linarith only [he]
  have h2 : g*(27*(3*d^2+2*d+6)-27*u-(9*f*d+f^2+3*f))=
      f*(18*d*f^2+2754*d+f^3+6*f^2-153*f-4860) := by
    rw [hg]
    linarith only [congrArg (fun z => z*u) hu,congrArg (fun z => z*f) h1]
  refine ⟨h1,h2,?_⟩
  have h3 : 27*u=g+9*f*d+f^2+3*f := by omega
  rw [h3] at h2
  linarith only [congrArg (fun z => z*g) h2]

lemma cubic_coeff {p d r k u f : ℤ}
    (hp : 100 < p) (hp12 : p%12=11) (hd2 : d%6=2) (hd : 2 ≤ d)
    (hr : r=p+d) (hd' : 4*d < r) (hk3 : k^3 ≤ 2*p)
    (hs : (p-1)*d^2 < k*r^2)
    (hf : f%12=4) (hu : u=3*d^2+2*d+6-f*r)
    (hur : u*r=d^3+d^2+6*d-6) :
    8 ≤ d ∧ 4 ≤ f ∧ f ≤ 4*k ∧ f ≤ d ∧ f^2 ≤ 23*d ∧
    0 ≤ u ∧ 3*u ≤ d^2 ∧ f*p ≤ 4*d^2 := by
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  have hu0 : 0 ≤ u := by
    by_contra! hh
    linarith only [hur, mul_neg_of_neg_of_pos hh hr0,hd,sq_nonneg d,
      show 0 ≤ d^3 by positivity]
  have hu' : u ≤ d^2 := by
    apply le_of_mul_le_mul_right _ hr0
    rw [hur]
    linarith only [mul_le_mul_of_nonneg_right hd'.le (sq_nonneg d),
      mul_le_mul_of_nonneg_right hd (sq_nonneg d),
      show 2*d≤d^2 by nlinarith, sq_nonneg d]
  have hf0 : 4 ≤ f := by
    have hh : 0 < f*r := by nlinarith
    have h1 := pos_of_mul_pos_left hh hr0.le
    omega
  have hd8 : 8 ≤ d := by
    by_contra! hh
    obtain rfl : d=2 := by omega
    nlinarith
  have ha : 3*d^2+2*d+6 ≤ 4*d^2 := by nlinarith
  have hfr : f*r ≤ 4*d^2 := by linarith
  have hfd : f ≤ d := by nlinarith
  have hfp : f*p ≤ 4*d^2 := by nlinarith
  have hfk : f ≤ 4*k := by
    have h0 : 3*r ≤ 4*(p-1) := by omega
    have h1 := mul_le_mul_of_nonneg_right h0 (sq_nonneg d)
    have h2 : 3*d^2 < 4*k*r := by
      apply lt_of_mul_lt_mul_right _ hr0.le
      linarith only [h1,hs]
    have h3 : f*r < (4*k+1)*r := by linarith
    have h4 := lt_of_mul_lt_mul_right h3 hr0.le
    omega
  have hf2 : f^2 ≤ 23*d := by
    have hf3 := pow_le_pow_left₀ (show 0≤f by omega) hfk 3
    have h1 : f^3 ≤ 128*p := by linarith only [hf3,hk3]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0≤f by omega)
    by_contra! hh
    have h3 := pow_le_pow_left₀ (show 0≤23*d by omega) hh.le 2
    linarith only [h2,h3,hfp,show 0 < d^2 by positivity]
  have hu3 : 3*u ≤ d^2 := by
    apply le_of_mul_le_mul_right _ hr0
    rw [mul_assoc,hur]
    linarith only [mul_le_mul_of_nonneg_right hd'.le (sq_nonneg d),
      mul_le_mul_of_nonneg_right hd8 (sq_nonneg d),
      show 8*d≤d^2 by nlinarith, sq_nonneg d]
  exact ⟨hd8,hf0,hfk,hfd,hf2,hu0,hu3,hfp⟩

lemma cubic_gap {p d u f g : ℤ}
    (hd8 : 8 ≤ d) (hf : 4 ≤ f) (hfd : f ≤ d)
    (hf2 : f^2 ≤ 23*d) (hu : 3*u ≤ d^2) (hfp : f*p ≤ 4*d^2)
    (hg : g%12=2)
    (he : g*(27*(3*d^2+2*d+6)-27*u-(9*f*d+f^2+3*f))=
      f*(18*d*f^2+2754*d+f^3+6*f^2-153*f-4860)) :
    2 ≤ g ∧ g ≤ 8*f+48 ∧ p ≤ 16*f^5 := by
  have hd : 0 < d := by omega
  have hf' : 0 < f := by omega
  have h1 : 60*d^2 ≤ 27*(3*d^2+2*d+6)-27*u-(9*f*d+f^2+3*f) := by nlinarith
  have h2 : 0 < 18*d*f^2+2754*d+f^3+6*f^2-153*f-4860 := by
    linarith only [hfd,hd8,show 0≤18*d*f^2 by positivity,show 0≤f^3 by positivity,sq_nonneg f]
  have hg' : 2 ≤ g := by
    have ht := mul_pos hf' h2
    rw [←he] at ht
    have := pos_of_mul_pos_left ht ((show 0≤60*d^2 by positivity).trans h1)
    omega
  have h3 := (mul_le_mul_of_nonneg_left h1 (show 0 ≤ g by omega)).trans he.le
  have h4 : 60*g*d^2 ≤ 19*d*f^3+2754*d*f+6*f^3 := by
    linarith only [h3,mul_le_mul_of_nonneg_right hfd (show 0≤f^3 by positivity),
      hf',sq_nonneg f]
  have hg8 : g ≤ 8*f+48 := by
    apply le_of_mul_le_mul_right _ (show 0<60*d^2 by positivity)
    linarith only [h4,mul_le_mul_of_nonneg_right hf2 (show 0≤d*f by positivity),
      mul_le_mul_of_nonneg_left hfd hd.le,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hf'.le hfd 2) hf'.le,show 0≤f*d^2 by positivity,sq_nonneg d]
  have hd2 : d ≤ 2*f^3 := by
    apply le_of_mul_le_mul_left _ (show 0<120*d by positivity)
    linarith only [h4,mul_le_mul_of_nonneg_right hg' (sq_nonneg d),
      mul_le_mul_of_nonneg_right (show 16≤f^2 by nlinarith) (show 0≤d*f by positivity),
      mul_le_mul_of_nonneg_right hd8 (show 0≤f^3 by positivity),
      show 0≤d*f^3 by positivity]
  refine ⟨hg',hg8,?_⟩
  apply le_of_mul_le_mul_left _ hf'
  linarith only [hfp,pow_le_pow_left₀ hd.le hd2 2]

lemma grows_cube {n : ℕ} (hn : 240≤n) : 3*16^4*(4*n)^20 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 240*(4*(k+1))≤241*(4*k) := by omega
    have h2 := Nat.pow_le_pow_left h1 20
    rw [mul_pow 240,mul_pow 241] at h2
    rw [pow_succ 2 k]
    norm_num at h2
    omega

lemma cube_count {p k : ℕ} (hp : 100 < p) (hp' : p%12=11)
    (hh : 2^k ∣ 2*p^4+8*p^2+14*p+12) (hl : p ≤ 16*(4*k)^5) :
    k ≤ 63 := by
  have hk : k < 240 := by
    by_contra! ht
    have h1 := Nat.pow_le_pow_left hl 4
    rw [mul_pow 16,← pow_mul] at h1
    norm_num at h1
    have h2 := count_bound (by omega : 11≤p) hh
    have h3 := grows_cube ht
    omega
  have hp0 : p < 6085586333288300115 := by
    have hx := Nat.pow_le_pow_left (show 4*k≤960 by omega) 5
    norm_num at hx
    omega
  by_contra! ht
  have h1 := odd_long hp' (le_refl 63) ht hh
  rw [Nat.mod_eq_of_lt (hp0.trans (by decide : 6085586333288300115 < 2^63)),
    Nat.mod_eq_of_lt (by decide : 6085586333288300115 < 2^63)] at h1
  exact Nat.ne_of_lt hp0 h1

lemma check_discr {f g x : ℤ}
    (hf : f%12=4) (hg : g%12=2)
    (hf0 : 4≤f) (hf1 : f≤252) (hg0 : 2≤g) (hg1 : g≤8*f+48)
    (he : x^2+(5778*f*g+153*g^2)=(f^2+g)^3+153*f^2*(2*f^2+g+153)) : False := by
  let i := f.toNat/12
  let j := g.toNat/12
  have hi : i < 21 := by unfold i;omega
  have hj : j < 8*i+7 := by unfold i j;omega
  have hf2 : f = ↑(4+12*i : ℕ) := by unfold i;omega
  have hg2 : g = ↑(2+12*j : ℕ) := by unfold j;omega
  let A := ((4+12*i)^2+(2+12*j))^3+153*(4+12*i)^2*(2*(4+12*i)^2+(2+12*j)+153)
  let B := 5778*(4+12*i)*(2+12*j)+153*(2+12*j)^2
  have hh : A < B ∨ ∃ u : ℕ, u^2+B < A ∧ A < (u+1)^2+B := by
    rcases discr ⟨i,hi⟩ ⟨j,hj⟩ with h'|h'
    · exact Or.inl h'
    · exact Or.inr ⟨_,h'⟩
  have he' : x^2+B=(A:ℤ) := by
    unfold A B
    rw [hf2,hg2] at he
    push_cast at he ⊢
    exact he
  rcases hh with h'|⟨u,hu,hu'⟩
  · zify at h'
    linarith only [h',he',sq_nonneg x]
  zify at hu hu'
  by_cases hx : x<0
  · rcases lt_or_ge (u:ℤ) (-x) with hh|hh
    · nlinarith only [he',hu',show (u:ℤ)+1≤-x by omega, show (0:ℤ)≤u by positivity]
    · nlinarith only [he',hu,hx,hh]
  · rcases lt_or_ge (u:ℤ) x with hh|hh
    · nlinarith only [he',hu',show (u:ℤ)+1≤x by omega, show (0:ℤ)≤u by positivity]
    · nlinarith only [he',hu,hx,hh]

lemma cubic_except {p r k : ℕ} (hp : 11 ≤ p) (hp12 : p%12=11)
    (hr : p+2≤r) (hr6 : (r-p)%6=2)
    (hh : 2^k ∣ 2*p^4+8*p^2+14*p+12)
    (hs : (p-1)*(r-p)^2 < k*r^2)
    (hd : r^2 ∣ p^2*(p-1)+6*p+6) : False := by
  obtain ⟨hp',hk,_,hd'⟩ := large_cube hp hp12 hr hh hs hd
  obtain ⟨e,he⟩ := hd
  zify [show p≤r by omega,show 1≤p by omega] at he hs hk hd'
  let d := (r:ℤ)-p
  let f := (e:ℤ)-p+2*d+1
  let u := 3*d^2+2*d+6-f*r
  let g := 27*u-9*f*d-f^2-3*f
  have hd6 : d%6=2 := by unfold d;omega
  have hr' : (r:ℤ)=p+d := by unfold d;omega
  have hpm : (p:ℤ)%12=11 := by omega
  obtain ⟨hf,hg⟩ := cubic_residues (f:=f) (g:=g) (u:=u) hpm hd6 hr' he rfl rfl rfl
  obtain ⟨hu,hg',hx⟩ := cubic_quadratic (f:=f) (g:=g) (u:=u) hr' he rfl rfl rfl
  obtain ⟨hd8,hf0,hfk,hfd,hf2,_,hu',hfp⟩ :=
    cubic_coeff (by omega : (100:ℤ)<p) hpm hd6 (by unfold d;omega) hr' hd' hk hs hf rfl hu
  obtain ⟨hg0,hg1,hpf⟩ := cubic_gap hd8 hf0 hfd hf2 hu' hfp hg hg'
  have hl : p ≤ 16*(4*k)^5 := by
    zify
    exact hpf.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0≤f by omega) hfk 5) (by decide))
  have hki := cube_count hp' hp12 hh hl
  exact check_discr hf hg hf0 (by omega) hg0 hg1 hx

lemma Pair.no_cube (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r.Prime) (hr' : p+2≤r)
    (he : m=r^3*v) (hs : Squarefree v) (hc : r.Coprime v) : False := by
  have hv := (Pair.rest h) hr (by decide : 3≠0) he
  have hh := (Pair.count_sf h) he (hc.pow_left 3) hs
  have hd : r^2 ∣ p^2*(p-1)+6*p+6 := by
    apply (Pair.divisor h)
    · rw [he,pow_succ r 2,mul_assoc]
      exact dvd_mul_right _ _
    · rw [he,Nat.totient_mul (hc.pow_left 3),Nat.totient_prime_pow_succ hr 2,mul_assoc]
      exact dvd_mul_right _ _
  have hr6 : (r-p)%6=2 := by
    have hp := h.2.2.2.1
    have hp' := h.2.2.2.2.2.1
    have hr2 := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hr3 : ¬ 3 ∣ r := fun hh => (show 3≠1 by decide)
      (((Nat.dvd_prime hr).mp hh).resolve_right (by omega))
    have hn : r%3≠2 := by
      intro hn
      have h1 := h.2.2.2.2.2.2.2.2.1
      rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 3),
        sigma_one_apply_prime_pow hr] at h1
      simp [Finset.sum_range_succ,Nat.mul_mod,Nat.add_mod,Nat.pow_mod,hn] at h1
    omega
  exact cubic_except h.2.2.2.1 h.2.2.2.2.2.1 hr' hr6 hh ((Pair.cube_slope h) hr hr' he hs hc hv) hd

lemma Pair.tail_count (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {a : ℕ} (ha : a ≠ 0)
    (he : m=a^2*v) (hs : Squarefree v) :
    3 ≤ v.primeFactorsList.length := by
  rw [← List.toFinset_card_of_nodup hs.nodup_primeFactorsList, Nat.toFinset_factors]
  apply h.2.2.2.2.2.2.2.2.2.1.trans
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht,hodd⟩ := Finset.mem_filter.mp ht
  refine Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp ht).1,?_,hs.ne_zero⟩
  by_contra hd
  rw [he,Nat.factorization_mul (pow_ne_zero _ ha) hs.ne_zero,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd hd,
    Nat.odd_iff] at hodd
  omega

lemma Pair.tail_primes (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {a : ℕ} (he : m=a*v)
    (hc : a.Coprime v) (hs : Squarefree v) :
    ∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1 := by
  intro t ht
  obtain ⟨htp,htd,_⟩ := Nat.mem_primeFactors.mp ht
  have hd : t ∣ m := by rw [he];exact htd.trans (dvd_mul_left _ _)
  have hb := (Pair.prime_big h) htp hd
  have hp := h.2.2.2.1
  have ht2 := htp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ht3 : ¬ 3 ∣ t := fun hh => (show 3≠1 by decide)
    (((Nat.dvd_prime htp).mp hh).resolve_right (by omega))
  have hσ : t+1 ∣ σ 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime hc,(sf_products hs).2]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x+1) ht) _
  have ht' : ¬3 ∣ t+1 := fun h' => by have := h'.trans hσ;have := h.2.2.2.2.2.2.2.2.1;omega
  have h13 : t%3=1 := by omega
  exact ⟨hb,by omega⟩

lemma prime_sigma_residues (hs : Squarefree v)
    (ht : ∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1) :
    6^v.primeFactorsList.length ∣ v.totient ∧
    σ 1 v ≡ 2^v.primeFactorsList.length [MOD 3] ∧
    (σ 1 v)^2 ≡ 4^v.primeFactorsList.length * v [MOD 9] := by
  rw [← List.toFinset_card_of_nodup hs.nodup_primeFactorsList, Nat.toFinset_factors,
    (sf_products hs).1,(sf_products hs).2]
  refine ⟨?_,?_,?_⟩
  · rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro x hx
    have := (ht x hx).2
    omega
  · rw [← Finset.prod_const]
    exact Nat.ModEq.prod fun x hx => by have := ht x hx; unfold Nat.ModEq;omega
  · have h1 : (∏ x ∈ v.primeFactors, (x+1)^2) ≡
        (∏ x ∈ v.primeFactors, 4*x) [MOD 9] := by
      apply Nat.ModEq.prod
      intro t ht'
      have hx := (ht t ht').2
      rcases (show t%9=1 ∨ t%9=4 ∨ t%9=7 by omega) with h|h|h <;>
        simp [Nat.ModEq,Nat.pow_mod,Nat.add_mod,Nat.mul_mod,h]
    rwa [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_const,
      Nat.prod_primeFactors_of_squarefree hs] at h1

lemma two_mod (k : ℕ) : 2^k%3=1 → k%2=0 := by
  intro h
  have h' : 2^(2*(k/2)) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow (k/2)
  have hk : k%2=0 ∨ k=2*(k/2)+1 := by omega
  rcases hk with h0|h0
  · exact h0
  rw [show 2^k=2^(2*(k/2))*2 by conv_lhs => rw [h0,pow_succ]] at h
  have h1 := h'.mul_right 2
  unfold Nat.ModEq at h1
  omega

lemma four_mod (k : ℕ) : 4^k ≡ 3*k+1 [MOD 9] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul_right 4).trans (by unfold Nat.ModEq;omega)

lemma mod_sq_minus {r : ℕ} (hr : r%6=5) :
    (1+r+r^2)%3=1 ∧ (1+r+r^2)^2 ≡ r^2 [MOD 9] := by
  constructor
  · simp [Nat.pow_mod,Nat.add_mod,show r%3=2 by omega]
  · rcases (show r%9=2 ∨ r%9=5 ∨ r%9=8 by omega) with h|h|h <;>
      simp [Nat.ModEq,Nat.pow_mod,Nat.add_mod,h]

lemma Pair.tail_mod (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : r%6=5) (hs : s%6=5)
    (he : m=r^2*s^2*v) (hσ : σ 1 m=(1+r+r^2)*(1+s+s^2)*σ 1 v)
    (hf : Squarefree v) (ht : ∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1) :
    6^v.primeFactorsList.length ∣ v.totient ∧
    v.primeFactorsList.length%2=0 ∧
    (σ 1 m)^2 ≡ (3*v.primeFactorsList.length+1)*m [MOD 9] := by
  obtain ⟨h6,h3,h9⟩ := prime_sigma_residues hf ht
  obtain ⟨hr1,hr2⟩ := mod_sq_minus hr
  obtain ⟨hs1,hs2⟩ := mod_sq_minus hs
  refine ⟨h6,two_mod _ ?_,?_⟩
  · have ha := h.2.2.2.2.2.2.2.2.1
    rw [hσ,Nat.mul_mod, Nat.mul_mod _ (1+s+s^2), hr1,hs1] at ha
    unfold Nat.ModEq at h3
    simp only [mul_one, Nat.one_mod, one_mul, Nat.mod_mod] at ha
    exact h3.symm.trans ha
  · rw [hσ,he,mul_pow,mul_pow]
    have h1 := (hr2.mul hs2).mul (h9.trans ((four_mod _).mul_right v))
    rwa [show r^2*s^2*((3*v.primeFactorsList.length+1)*v)=
        (3*v.primeFactorsList.length+1)*(r^2*s^2*v) by ring] at h1

lemma Pair.tail_p (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) {k : ℕ} (hq : q%9=7)
    (h9 : (σ 1 m)^2 ≡ (3*k+1)*m [MOD 9]) :
    p%9=(3*k+2)%9 := by
  have hp := h.2.2.2.2.2.1
  have h1 : σ 1 m=m+p^2+(p+1)*(q+1)+2 := by
    zify
    linarith only [(Pair.excess h),(Pair.defect h)]
  have hm := congrArg (· % 9) h.2.2.2.2.2.2.2.2.2.2.1
  rw [Nat.mul_mod,Nat.pow_mod,hq] at hm
  have ha := congrArg (· % 9) h1
  rw [Nat.ModEq,Nat.pow_mod,Nat.mul_mod] at h9
  rcases (show p%9=2 ∨ p%9=5 ∨ p%9=8 by omega) with h'|h'|h' <;>
    norm_num [Nat.add_mod,Nat.pow_mod,Nat.mul_mod,h',hq] at hm ha
  · have hm' : m%9=4 := by omega
    rw [hm'] at ha h9
    rw [ha] at h9
    norm_num at h9
    omega
  · have hm' : m%9=7 := by omega
    rw [hm'] at ha h9
    rw [ha] at h9
    norm_num at h9
    omega
  · have hm' : m%9=1 := by omega
    rw [hm'] at ha h9
    rw [ha] at h9
    norm_num at h9
    omega

lemma q_residue (hp : p%12=11) (hq : q%3=1) (hq8 : q%8=3)
    (h : p*(p-1)*(q-1)%27=12) : q%216=115 := by
  have h1 : p*(p-1)%9=2 := by
    rcases (show p%9=2 ∨ p%9=5 ∨ p%9=8 by omega) with h'|h'|h'
    · rw [Nat.mul_mod,h',show (p-1)%9=1 by omega]
    · rw [Nat.mul_mod,h',show (p-1)%9=4 by omega]
    · rw [Nat.mul_mod,h',show (p-1)%9=7 by omega]
  have he : p*(p-1)*(q-1) ≡ 2*(q-1) [MOD 27] := by
    have h2 := (show p*(p-1) ≡ 2 [MOD 9] from h1).mul_right ((q-1)/3)
    rw [Nat.modEq_iff_dvd] at h2 ⊢
    have h3 := mul_dvd_mul_left (3:ℤ) h2
    have h4 : (q-1)/3*3 = q-1 := by omega
    rw [←h4]
    convert h3 using 1
    · rfl
    · decide
    · simp only [Nat.cast_mul,Nat.cast_ofNat]
      ring
  unfold Nat.ModEq at he
  omega

lemma double_slope (p B A D M T X Z k : ℤ) (hp : 11 ≤ p)
    (hb : p^2 ≤ B) (ha : 0 < A) (hab : 1 ≤ B-A)
    (hm : 0 ≤ M) (hd : 1 ≤ D) (ht : 0 < T) (hk : 0 ≤ k)
    (h1 : M < p*T) (h2 : p*T-M<p^3) (h3 : (p-1)*X<T^2)
    (h4 : B*T-A*M=B^2*(B-A)*D)
    (h5 : B^4*Z ≤ X) (h6 : D^2 ≤ k*Z) :
    p*A < B ∧ (p-1)*(B-p*A)^2 < k*(B-A)^2 := by
  have hp0 : 0<p := by omega
  have hb0 : 0<B := by nlinarith
  have h7 : p*A < B := by
    by_contra! hh
    have h8 : p*B^2 ≤ p*(B^2*(B-A)*D) := by
      have h9 := le_mul_of_one_le_right (sq_nonneg B) hab
      exact mul_le_mul_of_nonneg_left
        (h9.trans (le_mul_of_one_le_right ((sq_nonneg B).trans h9) hd)) hp0.le
    linarith only [mul_lt_mul_of_pos_left h2 hb0, mul_le_mul_of_nonneg_left hh
      hm,
      h8,congrArg (fun x => p*x) h4,mul_le_mul_of_nonneg_left hb (show 0≤p*B by positivity)]
  have h8 : (B-p*A)*T < B^2*(B-A)*D := by
    linarith only [h4,mul_lt_mul_of_pos_left h1 ha]
  have h9 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr h7.le) ht.le) h8.le 2
  have h10 := mul_le_mul_of_nonneg_left h9 (show 0≤p-1 by omega)
  have h11 := mul_le_mul_of_nonneg_left h6
    (show 0≤(p-1)*B^4*(B-A)^2 by
      have : 0≤p-1 := by omega
      positivity)
  have h12 := mul_le_mul_of_nonneg_left h5
    (show 0≤(p-1)*k*(B-A)^2 by
      have : 0≤p-1 := by omega
      positivity)
  have hk' : 0 < k := by
    rcases hk.eq_or_lt with h|h
    · rw [←h] at h6
      nlinarith
    exact h
  have h13 := mul_lt_mul_of_pos_left h3
    (show 0 < k*(B-A)^2 by
      have : 0<B-A := by omega
      positivity)
  refine ⟨h7,?_⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg T)
  linarith only [h10,h11,h12,h13]

set_option maxHeartbeats 600000 in
lemma Pair.double_bound (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hr : p+2 ≤ r) (hs : p+2 ≤ s)
    (hf : Squarefree v) (hv : 1 < v) (he : m=r^2*s^2*v)
    (hφ : m.totient=r*s*((r-1)*(s-1))*v.totient)
    (hσ : σ 1 m=(1+r+r^2)*(1+s+s^2)*σ 1 v) :
    p*(r+s-1)<r*s ∧
    (p-1)*(r*s-p*(r+s-1))^2 < v.primeFactorsList.length*((r-1)*(s-1))^2 := by
  have hp : (11:ℤ)≤p := by exact_mod_cast h.2.2.2.1
  have hv' : (1:ℤ)≤(v:ℤ)-v.totient := by have := Nat.totient_lt _ hv;omega
  have hn : 1 < m := by
    have hh := h.2.2.2.2.2.2.2.2.2.2.2.1
    have hq := h.2.2.2.2.1
    have hpl := h.2.2.2.1
    omega
  have ht : (0:ℤ)<(m:ℤ)-m.totient := by have := Nat.totient_lt _ hn;omega
  have h0 : (p:ℤ)*((m:ℤ)-m.totient)-m<(p:ℤ)^3 := by
    rw [(Pair.defect h)]
    linarith only [(Pair.gap h),show 6*(p:ℤ)+6<(p:ℤ)^2 by nlinarith]
  zify [show 1≤r by omega,show 1≤ s by omega] at he hφ hσ hr hs
  have hZ := (sf_moments (a:=0) hf (by intros;omega)).1
  obtain ⟨h1,h2⟩ := double_slope p ((r:ℤ)*s) (r+s-1) (v-v.totient) m (m-m.totient)
    (m^2-(σ 1 m:ℤ)*m.totient) (v^2-(σ 1 v:ℤ)*v.totient) v.primeFactorsList.length hp
    (by nlinarith) (by omega) (by nlinarith) (by positivity) hv' ht (by positivity)
    (Pair.strict_defect h) h0 (Pair.strict_chi h) (by rw [he,hφ];ring) (by
      rw [he,hφ,hσ]
      linarith only [mul_nonneg (show (0:ℤ)≤(r:ℤ)*s*(r^3+s^3-1) by
        have : (0:ℤ)≤(r:ℤ)^3+s^3-1 := by
          have : (1:ℤ)≤(r:ℤ)^3 := one_le_pow₀ (by omega)
          have : (0:ℤ)≤(s:ℤ)^3 := by positivity
          omega
        positivity) (show (0:ℤ)≤(σ 1 v:ℤ)*v.totient by positivity)]) hZ
  have h1' : p*(r+s-1)<r*s := by zify [show 1≤r+s by omega];exact h1
  refine ⟨h1',?_⟩
  zify [show 1≤r+s by omega,show 1≤r by omega,show 1≤ s by omega,h.1.pos,h1'.le]
  rw [show ((r:ℤ)-1)*(s-1)=(r:ℤ)*s-(r+s-1) by ring]
  exact h2

lemma tail_four (hs : Squarefree v) (h4 : v.primeFactorsList.length=4)
    (ht : ∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1) :
    ∃ x y z t : ℕ, x.Prime ∧ y.Prime ∧ z.Prime ∧ t.Prime ∧
      p+2 ≤ x ∧ x<y ∧ y<z ∧ z<t ∧ x%6=1 ∧ y%6=1 ∧ z%6=1 ∧ t%6=1 ∧
      v=x*y*z*t ∧ v.totient=(x-1)*(y-1)*(z-1)*(t-1) ∧
      σ 1 v=(x+1)*(y+1)*(z+1)*(t+1) := by
  obtain ⟨x,y,z,t,hL⟩ := List.length_eq_four.mp h4
  have hp : ∀ a ∈ [x,y,z,t], a.Prime ∧ p+2 ≤ a ∧ a%6=1 := by
    rw [←hL]
    intro a ha
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hs.ne_zero).mp ha
    exact ⟨hp,ht _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne_zero⟩)⟩
  have hn := hs.nodup_primeFactorsList
  have hl := (Nat.primeFactorsList_sorted v).pairwise
  rw [hL] at hn hl
  simp at hn hl hp
  refine ⟨x,y,z,t,hp.1.1,hp.2.1.1,hp.2.2.1.1,hp.2.2.2.1,hp.1.2.1,
    by omega,by omega,by omega,hp.1.2.2,hp.2.1.2.2,hp.2.2.1.2.2,hp.2.2.2.2.2,?_⟩
  have he := Nat.prod_primeFactorsList hs.ne_zero
  rw [hL] at he
  refine ⟨by simpa [mul_assoc] using he.symm,?_⟩
  rw [(sf_products hs).1,(sf_products hs).2,←Nat.toFinset_factors,
    List.prod_toFinset _ hs.nodup_primeFactorsList,List.prod_toFinset _ hs.nodup_primeFactorsList,hL]
  simp [mul_assoc]

lemma square_odd (n : ℕ) (hn : n%2=1) : n^2%8=1 := by
  rw [Nat.pow_mod]
  rcases (show n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 by omega) with h|h|h|h <;> rw [h]

lemma Pair.tail_eight (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) (hq : q%8=3) (hr : r%6=5) (hs : s%6=5)
    (he : m=r^2*s^2*v) : v%8=5 := by
  have hp := h.2.2.2.2.2.1
  have hh := congrArg (· % 8) h.2.2.2.2.2.2.2.2.2.2.1
  rw [he,Nat.add_mod,Nat.mul_mod,Nat.mul_mod (r^2),Nat.mul_mod (p^2),
    square_odd p (by omega),square_odd r (by omega),square_odd s (by omega),hq] at hh
  norm_num at hh
  omega

/-- Only two different squared bases can survive. -/
lemma Pair.only_double (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p) :
    ∃ r s v : ℕ, r.Prime ∧ s.Prime ∧ p+2 ≤ r ∧ p+2 ≤ s ∧ r < s ∧
      m=r^2*s^2*v ∧ Squarefree v ∧ (r*s).Coprime v := by
  rcases (Pair.classify h).resolve_left (Pair.no_sf h) with
    ⟨r,v,hr,hr',he,hs,hc⟩ | ⟨r,v,hr,hr',he,hs,hc⟩ | ⟨r,s,v,hr,hs,hr',hs',hrs,he,hv,hc⟩
  · exact ((Pair.no_square h) hr hr' he hs hc).elim
  · exact ((Pair.no_cube h) hr hr' he hs hc).elim
  rcases lt_or_gt_of_ne hrs with hh|hh
  · exact ⟨r,s,v,hr,hs,hr',hs',hh,he,hv,hc⟩
  · exact ⟨s,r,v,hs,hr,hs',hr',hh,by rw [he,mul_comm (s^2)],hv,
      by rwa [mul_comm s r]⟩

end EvenCubic

open EvenCubic SixResidues
namespace JumpGap
theorem half_bit {m p q r s v : ℕ} (hp : p%12=11) (hq : 11 ≤ q) (hr : r%6=5)
    (hφ : p*(p-1)*(q-1)=m.totient+12) (hσ : (1+p+p^2)*(q+1)=σ 1 m+4)
    (hT : m.totient=r*s*((r-1)*(s-1))*v.totient)
    (hU : σ 1 m=(1+r+r^2)*(1+s+s^2)*σ 1 v)
    (hv : Squarefree v) (ov : Odd v) :
    2^v.primeFactorsList.length ∣ p^4+4*p^2+7*p+6 := by
  obtain ⟨ht,hu⟩ := sf_two hv ov
  have h1 := Nat.mul_dvd_mul (show 2 ∣ p*(p-1) from dvd_mul_of_dvd_right (by omega) _)
    (show 2^v.primeFactorsList.length ∣ σ 1 m by rw [hU];exact hu.trans (dvd_mul_left _ _))
  have h2 : 2*2^v.primeFactorsList.length ∣ (1+p+p^2)*m.totient := by
    rw [hT]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by omega) _) _) ht) _
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
  convert Nat.dvd_sub h1 h2 using 1
  symm
  apply Nat.sub_eq_of_eq_add
  zify [show 1≤p by omega,show 1≤q by omega] at hφ hσ ⊢
  linear_combination (1+(p:ℤ)+p^2)*hφ - ((p:ℤ)*(p-1))*hσ

private theorem residues {k p : ℕ} (h : p%12=11) (hk : 3≤k) (he : k%2=0)
    (h9 : p%9=(3*k+2)%9) (hd : 2^k ∣ p^4+4*p^2+7*p+6) :
    (k=4 ∧ p%144=131) ∨ (6 ≤ k ∧ p%192=83) := by
  have ht : 2^(k+1) ∣ 2*p^4+8*p^2+14*p+12 := by
    rw [pow_succ',show 2*p^4+8*p^2+14*p+12 = 2*(p^4+4*p^2+7*p+6) by ring]
    exact Nat.mul_dvd_mul_left 2 hd
  by_cases h4 : k=4
  · have hh := odd_long h (by decide : 4≤63) (by omega) ht
    norm_num [h4] at hh h9
    omega
  · have hh := odd_long h (by decide : 6≤63) (by omega) ht
    norm_num at hh
    omega

theorem half_cubic {m p q : ℕ} (hmo : Odd m) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hp4 : p%4=3) (hq8 : q%8=3)
    (he : m+6=p^2*q) (ht : (m+6).totient=m.totient+12)
    (hu : σ 1 (m+6)=σ 1 m+4)
    (hcard : 3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card) :
    ∃ r s v k : ℕ, r.Prime ∧ s.Prime ∧ m=r^2*s^2*v ∧
    Squarefree v ∧ (r*s).Coprime v ∧ v%8=5 ∧
    (∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1) ∧
    p+6 ≤ r ∧ r+6 ≤ s ∧ r%6=5 ∧ s%6=5 ∧
    k=v.primeFactorsList.length ∧ k%2=0 ∧ p%9=(3*k+2)%9 ∧
    ((k=4 ∧ p%144=131) ∨ (6 ≤ k ∧ p%192=83)) ∧
    q%216=115 ∧ 3*p^2 ≤ q ∧ 6^k ∣ v.totient ∧
    2^k ∣ p^4+4*p^2+7*p+6 ∧
    r*s ∣ p^2*(p-1)+6*p+6 ∧
    p*(r+s-1) < r*s ∧
    (p-1)*(r*s-p*(r+s-1))^2 < k*((r-1)*(s-1))^2 := by
  have ht' := ht
  have hu' := hu
  rw [he] at ht' hu'
  obtain ⟨hp7,hqq,_⟩ := (Frontiers.remaining (j:=1) (d:=1) hp hq hne hp4 hq8
    (by decide) (by decide) hcard hmo (by simpa using ht')
      (.inl ⟨by simpa using he,by simpa using hu'⟩)).2.2 rfl rfl
  have hql : 11 ≤ q := by nlinarith
  have hn : ¬ 3 ∣ m := by
    intro bad
    have hd : 3 ∣ p^2*q := he ▸ dvd_add bad (by decide : 3 ∣ 6)
    rcases Nat.prime_three.dvd_mul.mp hd with d|d
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow d)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d
      omega
  obtain ⟨hq3,hp3,h27,_⟩ := cubeFilter hmo hn hp hq hne he ht hu hcard
  have hp12 : p%12=11 := by omega
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  have hq' : σ 1 q=q+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hq
  rw [he,Nat.totient_mul hc,Nat.totient_prime hq,Nat.totient_prime_pow_succ hp 1,pow_one] at ht
  rw [he,isMultiplicative_sigma.map_mul_of_coprime hc,hq',sigma_one_apply_prime_pow hp] at hu
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add] at hu
  have h3 : σ 1 m%3=1 := by
    have h1 := congrArg (· % 3) hu
    norm_num [Nat.mul_mod,Nat.add_mod,Nat.pow_mod,hp3,hq3] at h1
    omega
  have h1 : m.totient+p*(p+q-1)+6=m := by
    zify [hp.pos,hq.pos,show 1≤p+q by omega] at ht he ⊢
    linarith
  have h2 : σ 1 m+m.totient+3=2*m+q+2*p := by
    zify [hp.pos,hq.pos] at ht he hu ⊢
    linarith
  have h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 11 ≤ p ∧ 11 ≤ q ∧
      p%12=11 ∧ q%3=1 ∧ Odd m ∧ σ 1 m%3=1 ∧
      3≤(m.primeFactors.filter fun t => Odd (m.factorization t)).card ∧
      m+6=p^2*q ∧ m.totient+p*(p+q-1)+6=m ∧ σ 1 m+m.totient+3=2*m+q+2*p :=
    ⟨hp,hq,hne,by omega,hql,hp12,hq3,hmo,h3,hcard,he,h1,h2⟩
  obtain ⟨r,s,v,hr,hs,hr',hs',hrs,he,hv,hc⟩ := (Pair.only_double h)
  have hp0 := h.2.2.2.2.2.1
  have h216 := q_residue hp0 h.2.2.2.2.2.2.1 hq8 h27
  have hrc := (Nat.coprime_primes hr hs).mpr hrs.ne
  have hc' : (r^2*s^2).Coprime v := by rw [← mul_pow];exact hc.pow_left 2
  have htr : 6 ∣ r-p := (Pair.sq3 h) hr (by rw [he,mul_assoc])
    ((hrc.pow_right 2).mul_right (Nat.coprime_mul_iff_left.mp hc).1) hr'
  have hts : 6 ∣ s-p := (Pair.sq3 h) hs (by rw [he,mul_comm (r^2),mul_assoc])
    ((hrc.symm.pow_right 2).mul_right (Nat.coprime_mul_iff_left.mp hc).2) hs'
  have hr6 : r%6=5 := by omega
  have hs6 : s%6=5 := by omega
  have hT : m.totient=r*s*((r-1)*(s-1))*v.totient := by
    rw [he,Nat.totient_mul hc', Nat.totient_mul ((hrc.pow_left 2).pow_right 2),
      Nat.totient_prime_pow_succ hr 1,Nat.totient_prime_pow_succ hs 1]
    ring
  have hU : σ 1 m=(1+r+r^2)*(1+s+s^2)*σ 1 v := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime hc',
      isMultiplicative_sigma.map_mul_of_coprime ((hrc.pow_left 2).pow_right 2),
      sigma_one_apply_prime_pow hr,sigma_one_apply_prime_pow hs]
    simp [Finset.sum_range_succ]
  have he' : m=(r*s)^2*v := by rw [he,mul_pow]
  have hd : r*s ∣ p^2*(p-1)+6*p+6 := by
    apply (Pair.divisor h)
    · rw [he',pow_two,mul_assoc]
      exact dvd_mul_right _ _
    · rw [hT,mul_assoc]
      exact dvd_mul_right _ _
  have hk := (Pair.tail_count h) (mul_ne_zero hr.ne_zero hs.ne_zero) he' hv
  have hv' : 1 < v := by
    have hn := hv.ne_zero
    by_contra! hh
    simp [show v=1 by omega] at hk
  have htpr := (Pair.tail_primes h) he hc' hv
  obtain ⟨h6,h2,h9⟩ := (Pair.tail_mod h) hr6 hs6 he hU hv htpr
  have hp9 := (Pair.tail_p h) (by omega) h9
  have ov : Odd v := hmo.of_dvd_nat (by rw [he]; exact dvd_mul_left _ _)
  have hb := half_bit hp12 hql hr6 ht hu hT hU hv ov
  exact ⟨r,s,v,_,hr,hs,he,hv,hc,(Pair.tail_eight h) hq8 hr6 hs6 he,htpr,
    by omega,by omega,hr6,hs6,rfl,h2,hp9,residues hp12 hk h2 hp9 hb,
    h216,Pair.growth h,h6,hb,hd,(Pair.double_bound h) hr' hs' hv hv' he hT hU⟩

end JumpGap
namespace SmallTail
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_0 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+0)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_4 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+4)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_8 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+8)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_12 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+12)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_16 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+16)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_20 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+20)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_24 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+24)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_28 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+28)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_32 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+32)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_36 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+36)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_40 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+40)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_44 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+44)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_48 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+48)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_52 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+52)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_56 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+56)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_60 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+60)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_64 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+64)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem first_68 : ∀ i : Fin 1, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*(i.val+68)+131) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem first : ∀ i : Fin 69, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (144*i.val+131) := by
  intro i
  let T : Nat → Prop := (fun p : Nat =>
      let C := p^2*(p-1)+6*p+6
      let F := p^4+4*p^2+7*p+6
      ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
      ∀ i : Fin (p/3+1), let r := p+6*i.val
        r ∣ C → p < r → r%7 ≠ 0 →
        ∀ a : Fin (p/6+1), let z := 6*a.val+4
          let s := C/(r*z)
          r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
          24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2)
  by_cases b0 : i.val < 4
  · have h := first_0 ⟨i.val-0,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-0+0)+131=144*i.val+131 by omega)) h
  by_cases b4 : i.val < 8
  · have h := first_4 ⟨i.val-4,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-4+4)+131=144*i.val+131 by omega)) h
  by_cases b8 : i.val < 12
  · have h := first_8 ⟨i.val-8,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-8+8)+131=144*i.val+131 by omega)) h
  by_cases b12 : i.val < 16
  · have h := first_12 ⟨i.val-12,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-12+12)+131=144*i.val+131 by omega)) h
  by_cases b16 : i.val < 20
  · have h := first_16 ⟨i.val-16,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-16+16)+131=144*i.val+131 by omega)) h
  by_cases b20 : i.val < 24
  · have h := first_20 ⟨i.val-20,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-20+20)+131=144*i.val+131 by omega)) h
  by_cases b24 : i.val < 28
  · have h := first_24 ⟨i.val-24,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-24+24)+131=144*i.val+131 by omega)) h
  by_cases b28 : i.val < 32
  · have h := first_28 ⟨i.val-28,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-28+28)+131=144*i.val+131 by omega)) h
  by_cases b32 : i.val < 36
  · have h := first_32 ⟨i.val-32,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-32+32)+131=144*i.val+131 by omega)) h
  by_cases b36 : i.val < 40
  · have h := first_36 ⟨i.val-36,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-36+36)+131=144*i.val+131 by omega)) h
  by_cases b40 : i.val < 44
  · have h := first_40 ⟨i.val-40,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-40+40)+131=144*i.val+131 by omega)) h
  by_cases b44 : i.val < 48
  · have h := first_44 ⟨i.val-44,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-44+44)+131=144*i.val+131 by omega)) h
  by_cases b48 : i.val < 52
  · have h := first_48 ⟨i.val-48,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-48+48)+131=144*i.val+131 by omega)) h
  by_cases b52 : i.val < 56
  · have h := first_52 ⟨i.val-52,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-52+52)+131=144*i.val+131 by omega)) h
  by_cases b56 : i.val < 60
  · have h := first_56 ⟨i.val-56,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-56+56)+131=144*i.val+131 by omega)) h
  by_cases b60 : i.val < 64
  · have h := first_60 ⟨i.val-60,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-60+60)+131=144*i.val+131 by omega)) h
  by_cases b64 : i.val < 68
  · have h := first_64 ⟨i.val-64,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-64+64)+131=144*i.val+131 by omega)) h
  by_cases b68 : i.val < 69
  · have h := first_68 ⟨i.val-68,by omega⟩
    exact Eq.mp (congrArg T (show 144*(i.val-68+68)+131=144*i.val+131 by omega)) h
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_0 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+0)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_4 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+4)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_8 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+8)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_12 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+12)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_16 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+16)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_20 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+20)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_24 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+24)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_28 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+28)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_32 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+32)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_36 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+36)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_40 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+40)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_44 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+44)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem second_48 : ∀ i : Fin 4, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*(i.val+48)+83) := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem second : ∀ i : Fin 52, (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) (192*i.val+83) := by
  intro i
  let T : Nat → Prop := (fun p : Nat =>
      let C := p^2*(p-1)+6*p+6
      let F := p^4+4*p^2+7*p+6
      ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
      ∀ i : Fin (p/3+1), let r := p+6*i.val
        r ∣ C → p < r → r%7 ≠ 0 →
        ∀ a : Fin (p/6+1), let z := 6*a.val+4
          let s := C/(r*z)
          r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
          24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2)
  by_cases b0 : i.val < 4
  · have h := second_0 ⟨i.val-0,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-0+0)+83=192*i.val+83 by omega)) h
  by_cases b4 : i.val < 8
  · have h := second_4 ⟨i.val-4,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-4+4)+83=192*i.val+83 by omega)) h
  by_cases b8 : i.val < 12
  · have h := second_8 ⟨i.val-8,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-8+8)+83=192*i.val+83 by omega)) h
  by_cases b12 : i.val < 16
  · have h := second_12 ⟨i.val-12,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-12+12)+83=192*i.val+83 by omega)) h
  by_cases b16 : i.val < 20
  · have h := second_16 ⟨i.val-16,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-16+16)+83=192*i.val+83 by omega)) h
  by_cases b20 : i.val < 24
  · have h := second_20 ⟨i.val-20,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-20+20)+83=192*i.val+83 by omega)) h
  by_cases b24 : i.val < 28
  · have h := second_24 ⟨i.val-24,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-24+24)+83=192*i.val+83 by omega)) h
  by_cases b28 : i.val < 32
  · have h := second_28 ⟨i.val-28,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-28+28)+83=192*i.val+83 by omega)) h
  by_cases b32 : i.val < 36
  · have h := second_32 ⟨i.val-32,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-32+32)+83=192*i.val+83 by omega)) h
  by_cases b36 : i.val < 40
  · have h := second_36 ⟨i.val-36,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-36+36)+83=192*i.val+83 by omega)) h
  by_cases b40 : i.val < 44
  · have h := second_40 ⟨i.val-40,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-40+40)+83=192*i.val+83 by omega)) h
  by_cases b44 : i.val < 48
  · have h := second_44 ⟨i.val-44,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-44+44)+83=192*i.val+83 by omega)) h
  by_cases b48 : i.val < 52
  · have h := second_48 ⟨i.val-48,by omega⟩
    exact Eq.mp (congrArg T (show 192*(i.val-48+48)+83=192*i.val+83 by omega)) h
  omega

end SmallTail

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace SmallTail

private theorem small_r {r s p k : ℕ} (_hp : 11≤p) (hrs : r < s) (hk : 9*k ≤ p-1)
    (hs : (p-1)*(r*s-p*(r+s-1))^2 < k*((r-1)*(s-1))^2) :
    r < 3*p := by
  by_contra! bad
  have h : r*s ≤ 3*(r*s-p*(r+s-1)) := by
    have h1 := Nat.mul_le_mul_right s bad
    have h2 := Nat.mul_le_mul_left r (show 3*p ≤ s by omega)
    have h3 := Nat.mul_le_mul_left (3*p) (Nat.sub_le (r+s) 1)
    have h4 : 3*(p*(r+s-1)) ≤ 2*(r*s) := by linarith only [h1,h2,h3]
    omega
  have h1 := Nat.pow_le_pow_left
    ((Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le s 1)).trans h) 2
  linarith only [hs,Nat.mul_le_mul_left k h1,
    Nat.mul_le_mul_right ((r*s-p*(r+s-1))^2) hk]

theorem sieve {p r s k : ℕ} (hp : 11≤p) (hpp : p%12=11) (hr : r.Prime)
    (hpr : p+6 ≤ r) (hrs : r+6 ≤ s) (hr6 : r%6=5) (hs6 : s%6=5)
    (sel : (k=4 ∧ p%144=131) ∨ (6≤k ∧ p%192=83))
    (cap : 2^k ∣ p^4+4*p^2+7*p+6) (hd : r*s ∣ p^2*(p-1)+6*p+6)
    (hg : p*(r+s-1)<r*s)
    (hs : (p-1)*(r*s-p*(r+s-1))^2 < k*((r-1)*(s-1))^2) :
    10000 < p := by
  by_contra! lim
  have t : (fun p : Nat =>
  let C := p^2*(p-1)+6*p+6
  let F := p^4+4*p^2+7*p+6
  ¬2^(min 24 ((p-1)/9)+1) ∣ F ∧
  ∀ i : Fin (p/3+1), let r := p+6*i.val
    r ∣ C → p < r → r%7 ≠ 0 →
    ∀ a : Fin (p/6+1), let z := 6*a.val+4
      let s := C/(r*z)
      r < s → s%6=5 → r*s*z=C → p*(r+s-1) < r*s →
      24*((r-1)*(s-1))^2 ≤ (p-1)*(r*s-p*(r+s-1))^2) p := by
    rcases sel with ⟨_,h⟩|⟨_,h⟩
    · have e : 144*(p/144)+131=p := by omega
      exact e ▸ (first ⟨p/144,by omega⟩)
    · have e : 192*(p/192)+83=p := by omega
      exact e ▸ (second ⟨p/192,by omega⟩)
  obtain ⟨h1,h2⟩ := t
  have hk : k ≤ min 24 ((p-1)/9) := by
    by_contra! bad
    exact h1 ((pow_dvd_pow 2 bad).trans cap)
  have low := small_r hp (by omega : r < s) (by omega) hs
  have nz : r%7 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hrp : r ∣ p^2*(p-1)+6*p+6 := (dvd_mul_right r s).trans hd
  obtain ⟨z,hz⟩ := hd
  have zp : 0<z := by
    by_contra! h
    rw [show z=0 by omega,mul_zero] at hz
    omega
  have zl : z<p := by
    by_contra! h
    have he : p^2*(p-1)+6*p+6 < p^2*p := by
      zify [show 1≤p by omega]; nlinarith
    have hr' : p^2 ≤ r*s := by rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega)
    exact he.not_ge ((Nat.mul_le_mul hr' h).trans_eq hz.symm)
  have z6 : z%6=4 := by
    have h := congrArg (·%6) hz
    have a : p%6=5 := by omega
    have b : (p-1)%6=4 := by omega
    norm_num [Nat.mul_mod,Nat.add_mod,Nat.pow_mod,a,b,hr6,hs6] at h
    omega
  let i : Fin (p/3+1) := ⟨(r-p)/6,by omega⟩
  let u : Fin (p/6+1) := ⟨z/6,by omega⟩
  have ht := h2 i
  dsimp only at ht
  rw [show p+6*i.val=r by dsimp [i];omega] at ht
  have hh := ht hrp (by omega) nz u
  rw [show 6*u.val+4=z by dsimp [u];omega,hz,
    show r*s*z/(r*z)=s by
      rw [mul_right_comm r s z, Nat.mul_div_cancel_left _ (by have := hr.pos;positivity)]] at hh
  exact hs.not_ge ((Nat.mul_le_mul_right _ (show k≤24 by omega)).trans
    (hh (by omega) hs6 rfl hg))

theorem lower_bound {m p q : ℕ} (h : ∃ r s v k : ℕ, r.Prime ∧ s.Prime ∧ m=r^2*s^2*v ∧
    Squarefree v ∧ (r*s).Coprime v ∧ v%8=5 ∧
    (∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1) ∧
    p+6 ≤ r ∧ r+6 ≤ s ∧ r%6=5 ∧ s%6=5 ∧
    k=v.primeFactorsList.length ∧ k%2=0 ∧ p%9=(3*k+2)%9 ∧
    ((k=4 ∧ p%144=131) ∨ (6 ≤ k ∧ p%192=83)) ∧
    q%216=115 ∧ 3*p^2 ≤ q ∧ 6^k ∣ v.totient ∧
    2^k ∣ p^4+4*p^2+7*p+6 ∧
    r*s ∣ p^2*(p-1)+6*p+6 ∧
    p*(r+s-1) < r*s ∧
    (p-1)*(r*s-p*(r+s-1))^2 < k*((r-1)*(s-1))^2) : 10000 < p := by
  obtain ⟨r,s,v,k,hr,_,_,_,_,_,_,hpr,hrs,r6,s6,_,_,_,sel,_,_,_,cap,hd,hg,hs⟩ := h
  exact sieve (by omega) (by omega) hr hpr hrs r6 s6 sel cap hd hg hs

end SmallTail

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m p q : ℕ, Odd m → 1 < m → p.Prime → q.Prime → p ≠ q →
    p%4=3 → q%8=3 → m+6=p^2*q → (m+6).totient=m.totient+12 →
    σ 1 (m+6)=σ 1 m+4 →
    3 ≤ (m.primeFactors.filter fun t => Odd (m.factorization t)).card →
    10000 < p →
    (∃ r s v k : ℕ, r.Prime ∧ s.Prime ∧ m=r^2*s^2*v ∧
    Squarefree v ∧ (r*s).Coprime v ∧ v%8=5 ∧
    (∀ t ∈ v.primeFactors, p+2 ≤ t ∧ t%6=1) ∧
    p+6 ≤ r ∧ r+6 ≤ s ∧ r%6=5 ∧ s%6=5 ∧
    k=v.primeFactorsList.length ∧ k%2=0 ∧ p%9=(3*k+2)%9 ∧
    ((k=4 ∧ p%144=131) ∨ (6 ≤ k ∧ p%192=83)) ∧
    q%216=115 ∧ 3*p^2 ≤ q ∧ 6^k ∣ v.totient ∧
    2^k ∣ p^4+4*p^2+7*p+6 ∧
    r*s ∣ p^2*(p-1)+6*p+6 ∧
    p*(r+s-1) < r*s ∧
    (p-1)*(r*s-p*(r+s-1))^2 < k*((r-1)*(s-1))^2) → False

def H2 : Prop :=
  ∀ x r s j : ℕ, Odd x → 1 < x →
    r.Prime → s.Prime → r ≠ s → r%4=3 → s%8=3 → 2≤j →
    x+6=r^(2*j)*s → (x+6).totient=x.totient+12 → σ 1 (x+6)=σ 1 x+4 →
    3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card →
    x%3 ≠ 2 → (r ≠ 3 → s%3 ≠ 2) →
    x / (∏ p ∈ x.primeFactors, p) ∣ 6*(r*s+r+s-1) →
    (Squarefree x → 4 ≤ x.primeFactors.card) → False

def H3 : Prop :=
  ∀ x r s j d : ℕ, Odd x → 1 < x →
    r.Prime → s.Prime → r ≠ s → r%4=3 → s%8=3 → 1≤j → 5≤d → d%4=1 →
    x+6=r^(2*j)*s^d → (x+6).totient=x.totient+12 → σ 1 (x+6)=σ 1 x+4 →
    3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card →
    x%3 ≠ 2 → (r ≠ 3 → s%3 ≠ 2) →
    x / (∏ p ∈ x.primeFactors, p) ∣ 6*(r*s+r+s-1) →
    (r^(2*j-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) ∨
     s^(d-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ)) →
    (Squarefree x → 4 ≤ x.primeFactors.card) → False

theorem main : H1 → H2 → H3 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H2 := by
  intro cubic simple both x r s j d ox hx hr hs hne lr ls hj hd eq ht hu cnt
  have mod3 := MixedJump.half_mod_three hu
  have residue := fun h => MixedJump.half_residue hr h hd eq hu
  have dv := MixedJump.half_dvd hr hs hne hj hd eq ht
  have ht' := ht
  have hu' := hu
  rw [eq] at ht' hu'
  have cond := Frontiers.remaining hr hs hne lr ls hj hd cnt ox ht'
    (Or.inl ⟨eq,hu'⟩)
  have card : Squarefree x → 4 ≤ x.primeFactors.card := fun sq =>
    (cond.1.resolve_left (not_not.mpr sq)).1
  by_cases hd1 : d = 1
  · subst d
    rw [pow_one] at eq
    by_cases hj1 : j = 1
    · subst j
      rw [mul_one] at eq
      have tail := JumpGap.half_cubic ox hr hs hne lr ls eq ht hu cnt
      exact cubic x r s ox hx hr hs hne lr ls eq ht hu cnt (SmallTail.lower_bound tail) tail
    exact simple x r s j ox hx hr hs hne lr ls (by omega) eq ht hu cnt mod3 residue dv card
  exact both x r s j d ox hx hr hs hne lr ls hj (by omega) hd eq ht hu cnt mod3 residue dv
    (cond.2.1.resolve_left hd1) card

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R2
