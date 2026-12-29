import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1
import Mathlib

-- Reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H4.R2 of step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H2.R1.H4
-- Credit: @eruannaarte

/- The square times a prime is excluded at every size. The two open
steps separate higher even powers with a simple partner from the
case where both upper primes repeat. -/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R2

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

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355206 (@para1lel)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113703 (@theopavlove)
-- Source: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4577
-- (@ali-hamdan-007, the elementary excess inequality and arithmetic framework)
-- Related: https://github.com/lefttosolve2/open-math-agents/pull/142820
-- (@eruannaarte, classification for exactly five prime factors)
-- Related: https://lefttosolve.com/p/OeisA56777.comesFromPrimeQuadruple_of_a.R2.H2.R2.H2
-- (@walterreade, note on the small primes)

namespace LongPartner

variable {p q m r s v a : ℕ}

lemma Pair.nonzero (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : m ≠ 0 := by
  have hh := h.2.2.2.1
  rintro rfl
  simp at hh

lemma Pair.gap (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    (p:ℤ)^2*q+12=m ∨ (m:ℤ)+12=p^2*q := by exact_mod_cast h.2.2.2.2.1

lemma Pair.defect (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    (m.totient:ℤ)+p*(p+(q:ℤ)-1)=m := by
  have ht := h.2.2.2.2.2.1
  zify [show 1≤p+q by have := h.1.pos; omega] at ht
  exact ht

lemma Pair.excess (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    (σ 1 m:ℤ)+m.totient=2*m+(q:ℤ)+2*p+1 := by exact_mod_cast h.2.2.2.2.2.2

/-- A composite number with at least four prime factors has large cototient. -/
lemma defect_four {u : ℕ} (hu : 4 ≤ u.primeFactorsList.length) :
    ∃ v : ℕ, 8 ≤ v ∧ u ≤ v^2 ∧ u.totient + v ≤ u := by
  have hu0 : 0 < u := by by_contra! ht; simp [show u=0 by omega] at hu
  have hpr := Nat.minFac_prime (show u≠1 by rintro rfl; simp at hu)
  have hnp : ¬ u.Prime := by
    intro ht
    rw [primeFactorsList_prime ht] at hu
    simp at hu
  obtain ⟨v,hv⟩ := Nat.minFac_dvd u
  have hv0 : 0 < v := by by_contra! ht; simp [show v=0 by omega] at hv; omega
  have hmin : u.minFac ≤ v := by
    apply le_of_mul_le_mul_left _ hpr.pos
    simpa [← hv, pow_two] using Nat.minFac_sq_le_self hu0 hnp
  have hlen : 3 ≤ v.primeFactorsList.length := by
    have hh := (Nat.perm_primeFactorsList_mul hpr.ne_zero hv0.ne').length_eq
    rw [← hv, primeFactorsList_prime hpr, List.length_append, List.length_singleton] at hh
    omega
  refine ⟨v, ?_, ?_, ?_⟩
  · have lower : ∀ l : List ℕ, (∀ r ∈ l, Nat.Prime r) → 2^l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hh
        rw [List.length_cons, List.prod_cons, pow_succ, mul_comm]
        exact Nat.mul_le_mul (hh a (by simp)).two_le (ih fun r hr => hh r (by simp [hr]))
    have hv2 := lower v.primeFactorsList (fun _ hr => Nat.prime_of_mem_primeFactorsList hr)
    rw [Nat.prod_primeFactorsList hv0.ne'] at hv2
    exact (Nat.pow_le_pow_right (by decide : 0<2) hlen).trans hv2
  · have hh := Nat.mul_le_mul_right v hmin
    rwa [← hv, ← pow_two] at hh
  · suffices h : ∀ (a b : ℕ), a.Prime → (a*b).totient + b ≤ a*b by
      simpa only [← hv] using h _ v hpr
    intro a b ha
    induction b using Nat.strong_induction_on with
    | h b ih =>
      by_cases hb : b = 0
      · simp [hb]
      by_cases hd : a ∣ b
      · obtain ⟨c,rfl⟩ := hd
        have hc : 0 < c := by by_contra! ht; simp [show c=0 by omega] at hb
        rw [Nat.totient_mul_of_prime_of_dvd ha (dvd_mul_right _ _), ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (ih c (by nlinarith [ha.two_le]))
      rw [Nat.totient_mul_of_prime_of_not_dvd ha hd]
      have h := Nat.mul_le_mul_left (a-1) (Nat.totient_le b)
      have ha1 := ha.pos
      zify [ha1] at h ⊢
      linarith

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

lemma split_square {n : ℕ} (hn : n ≠ 0) (hr : r.Prime) (hd : r^2 ∣ n) :
    ∃ k v, ¬ r ∣ v ∧ n = r^(k+2)*v := by
  obtain ⟨a,ha⟩ := hd
  have ha0 : a ≠ 0 := by rintro rfl; simp [ha] at hn
  obtain ⟨k,v,hv,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0 r hr.ne_one
  exact ⟨k,v,hv,by rw [ha,hk,pow_add];ring⟩

/-- Keeping the top three powers of r in σ(r^a) for a ≥ 2, rather than
only the first two, gives a useful inequality involving both σ and φ. -/
lemma square_moments {n : ℕ} (hn : n ≠ 0) (hr : r.Prime) (hd : r^2 ∣ n) :
    (n:ℤ) ≤ (r:ℤ)*(n-n.totient : ℤ) ∧
    0 ≤ (r:ℤ)^2*(r-1)*((σ 1 n:ℤ)+n.totient-2*n)
      -r*(2*r+1)*(n-n.totient:ℤ)+(r+2)*n := by
  obtain ⟨k,v,hv,rfl⟩ := split_square hn hr hd
  have hc := (hr.coprime_iff_not_dvd.mpr hv).pow_left (k+2)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
    Nat.totient_prime_pow_succ hr (k+1)]
  have hs : r^(k+2)+r^(k+1)+r^k ≤ σ 1 (r^(k+2)) := by
    rw [sigma_one_apply_prime_pow hr, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    omega
  have hm := Nat.mul_le_mul_left (r^(k+2)+r^(k+1)+r^k) (show 2*v ≤ σ 1 v+v.totient from excess_nonneg v)
  have hh := Nat.mul_le_mul_right (σ 1 v) hs
  have hv' := Nat.totient_le v
  have hr' : (1:ℤ) ≤ r := by exact_mod_cast hr.pos
  push_cast [hr.pos, pow_succ]
  constructor
  · have H := Nat.mul_le_mul_left (r^(k+1)*(r-1)) hv'
    zify [hr.pos] at H
    push_cast [pow_succ] at H
    linarith only [mul_le_mul_of_nonneg_left H (by positivity : (0:ℤ)≤r)]
  · zify at hm hh
    push_cast [pow_succ] at hm hh
    have H := mul_nonneg (mul_nonneg (sq_nonneg (r:ℤ)) (sub_nonneg.mpr hr'))
      (add_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hh))
    linarith only [H]

lemma square_totient {n : ℕ} (hr : r.Prime) (hd : r^2 ∣ n) : r ∣ n.totient := by
  obtain ⟨a,rfl⟩ := hd
  rw [pow_two, mul_assoc, Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r a)]
  exact dvd_mul_right _ _

lemma Pair.divisor (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {c : ℕ} (hm : c ∣ m) (ht : c ∣ m.totient) :
    (c:ℤ) ∣ (p:ℤ)^2*(p-1)-((m:ℤ)-p^2*q) := by
  have hD : (c:ℤ) ∣ m := by exact_mod_cast hm
  have hF : (c:ℤ) ∣ m.totient := by exact_mod_cast ht
  have he : (p:ℤ)^2*(p-1)-((m:ℤ)-p^2*q) = p*((m:ℤ)-m.totient)-m := by
    linear_combination (p:ℤ)*(Pair.defect h)
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hD hF) _) hD

lemma Pair.big_square (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hd : r^2 ∣ m) :
    p ≤ r+3 := by
  by_contra! hh
  obtain ⟨h1,h2⟩ := square_moments (Pair.nonzero h) hr hd
  have ha : (r:ℤ)+4 ≤ p := by omega
  have hr1 : (1:ℤ) < r := by exact_mod_cast hr.one_lt
  have hp1 : (0:ℤ) < p := by omega
  have hpr : 0 ≤ (p:ℤ)*(r+2)-r*(r-1) := by nlinarith
  have hE : (p:ℤ)*((m:ℤ)-m.totient) ≤ m+(r:ℤ)*p*(p+2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<(r:ℤ)*(r-1) by
      exact mul_pos (by omega) (by omega))
    have hm := mul_nonneg hp1.le h2
    have hn := mul_nonneg hpr (sub_nonneg.mpr h1)
    have hu := (Pair.excess h)
    have ht := (Pair.defect h)
    linarith only [hm,hn,
      congrArg (fun z : ℤ => (r:ℤ)^2*(r-1)*p*z) hu,
      congrArg (fun z : ℤ => (r:ℤ)^2*(r-1)*z) ht]
  have hG : (m:ℤ) ≤ (p:ℤ)^2*q+12 := by rcases (Pair.gap h) with h'|h' <;> omega
  have hpG : 12 < (p:ℤ)*(p+8) := by nlinarith
  have hB := mul_le_mul_of_nonneg_right ha (show (0:ℤ)≤(p:ℤ)*(p+2) by positivity)
  linarith only [hE,hG,hpG,hB,congrArg (fun z : ℤ => (p:ℤ)*z) (Pair.defect h)]

lemma Pair.no_gap_two (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hd : r^2 ∣ m)
    (hro : Odd r) : p ≠ r+2 := by
  rintro rfl
  have hm := (dvd_pow_self r (by decide : (2:ℕ) ≠ 0)).trans hd
  have hD := (Pair.divisor h) hm (square_totient hr hd)
  have hR : ¬ (r:ℤ) ∣ 16 := by
    intro ha
    have hb : r ∣ 2^4 := by exact_mod_cast ha
    have he := (Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow hb)
    have := Nat.odd_iff.mp hro
    have := hr.two_le
    omega
  apply hR
  rcases (Pair.gap h) with hg|hg
  · rw [← hg] at hD
    have hh := dvd_sub hD (dvd_mul_right (r:ℤ) ((r:ℤ)^2+5*r+8))
    convert dvd_mul_of_dvd_right hh (-2:ℤ) using 1 <;> first | rfl | (push_cast; ring)
  · have h' : (m:ℤ) = (↑(r+2:ℕ):ℤ)^2*q-12 := by omega
    rw [h'] at hD
    convert dvd_sub hD (dvd_mul_right (r:ℤ) ((r:ℤ)^2+5*r+8)) using 1 <;> first | rfl | (push_cast; ring)

lemma Pair.odd_q (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : Odd q := by
  rcases h.2.1.eq_two_or_odd with h2 | ho
  · subst q
    have hop := Nat.odd_iff.mpr (h.1.eq_two_or_odd.resolve_left h.2.2.1)
    have hp2 := Nat.odd_iff.mp (hop.pow (n:=2))
    have hg := h.2.2.2.2.1
    obtain ⟨u,hu⟩ : ∃ u, m=2*u := ⟨m/2,by omega⟩
    have huo : Odd u := Nat.odd_iff.mpr (by omega)
    have hu0 : u≠0 := by have := Nat.odd_iff.mp huo; omega
    have hl := (Nat.perm_primeFactorsList_mul Nat.prime_two.ne_zero hu0).length_eq
    rw [← hu, primeFactorsList_two, List.length_append,List.length_singleton] at hl
    have hh := h.2.2.2.1
    obtain ⟨v,hv,hv2,hv'⟩ := defect_four (show 4≤u.primeFactorsList.length by omega)
    have ht := h.2.2.2.2.2.1
    have hs := h.2.2.2.2.2.2
    rw [hu, Nat.totient_two_mul_of_odd huo, show p*(p+2-1)=p^2+p by
      rw [show p+2-1=p+1 by omega];ring] at ht
    rw [hu, Nat.totient_two_mul_of_odd huo,
      isMultiplicative_sigma.map_mul_of_coprime huo.coprime_two_left,
      show σ 1 2 = 3 by decide] at hs
    have := excess_nonneg u
    have h' : v≤p := by omega
    have := Nat.pow_le_pow_left h' 2
    omega
  exact Nat.odd_iff.mpr ho

lemma Pair.odd_p (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : Odd p := by
  rcases h.1.eq_two_or_odd with h2 | ho
  · subst p
    obtain ⟨k,v,hv,hv'⟩ := Nat.exists_eq_two_pow_mul_odd (Pair.nonzero h)
    have hv1 := Nat.odd_iff.mp hv
    have hqo := Nat.odd_iff.mp (Pair.odd_q h)
    have hg := h.2.2.2.2.1
    have ht := h.2.2.2.2.2.1
    have hu := h.2.2.2.2.2.2
    norm_num at hg ht hu
    have hk : 3 ≤ k := by
      by_contra! hh
      interval_cases k <;> norm_num at hv' <;> omega
    have hφ : m.totient=2^(k-1)*v.totient := by
      rw [hv', Nat.totient_mul (hv.coprime_two_left.pow_left _),
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
      norm_num
    have hk' : k ≤ 4 := by
      by_contra! hh
      have h16 : 16 ∣ m.totient := hφ.symm ▸
        dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ k-1 by omega)) _
      have h32 : 32 ∣ m := hv'.symm ▸
        dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 5 ≤ k by omega)) _
      omega
    rcases (show k=3 ∨ k=4 by omega) with rfl|rfl
    · norm_num at hv' hφ
      have hv2 : 2 < v := by
        by_contra! hh
        have : v=1 := by omega
        rw [this] at hφ
        norm_num at hφ
        omega
      have := Nat.even_iff.mp (Nat.totient_even hv2)
      have := Nat.totient_le v
      omega
    · have hs : σ 1 m = 31*σ 1 v := by
        rw [hv', isMultiplicative_sigma.map_mul_of_coprime (hv.coprime_two_left.pow_left _)]
        rw [show σ 1 (2^4) = 31 by decide]
      norm_num at hv' hφ
      have := excess_nonneg v
      omega
  exact Nat.odd_iff.mpr ho

lemma Pair.odd_m (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : Odd m := by
  have := Nat.odd_iff.mp (((Pair.odd_p h).pow (n:=2)).mul (Pair.odd_q h))
  have := h.2.2.2.2.1
  exact Nat.odd_iff.mpr (by omega)

lemma Pair.no_three_single (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hm : 3 ∣ m) (ht : ¬ 3^2 ∣ m) :
    p ≠ 3 ∧ q ≠ 3 := by
  obtain ⟨u,hu⟩ := hm
  have hu0 : u ≠ 0 := by rintro rfl; exact (Pair.nonzero h) (by simp [hu])
  have hu3 : ¬ 3 ∣ u := fun hh => ht (by
    rw [hu,pow_two]
    exact Nat.mul_dvd_mul_left _ hh)
  have hlen : 4 ≤ u.primeFactorsList.length := by
    have hl := (Nat.perm_primeFactorsList_mul Nat.prime_three.ne_zero hu0).length_eq
    rw [← hu, primeFactorsList_prime Nat.prime_three, List.length_append, List.length_singleton] at hl
    have := h.2.2.2.1
    omega
  obtain ⟨v,hv,hv2,hv'⟩ := defect_four hlen
  have he := h.2.2.2.2.2.1
  have hg := h.2.2.2.2.1
  rw [hu, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hu3] at he
  constructor
  · rintro rfl
    norm_num at he hg
    omega
  · rintro rfl
    have hp3 : ¬ 3 ∣ p := fun hp => h.2.2.1
      ((Nat.dvd_prime h.1).mp hp |>.resolve_left (by decide)).symm
    have hs : p^2%3=1 := by
      rw [Nat.pow_mod]
      rw [Nat.dvd_iff_mod_eq_zero] at hp3
      rcases (show p%3=1 ∨ p%3=2 by omega) with h'|h' <;> rw [h']
    have hd : p*(p+3-1) = p^2+2*p := by rw [show p+3-1=p+2 by omega]; ring
    rw [Nat.dvd_iff_mod_eq_zero] at hu3
    have hpv : v < p := by omega
    have hpp : p^2 < u := by omega
    exact (Nat.not_le.mpr hpp) (hv2.trans (Nat.pow_le_pow_left hpv.le _))

lemma Pair.large (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : 5 ≤ p ∧ 5 ≤ q := by
  have hp := h.1.two_le
  have hq := h.2.1.two_le
  have hpo := Nat.odd_iff.mp (Pair.odd_p h)
  have hqo := Nat.odd_iff.mp (Pair.odd_q h)
  have hg := h.2.2.2.2.1
  by_contra! hh
  have hm : 3 ∣ m := by
    rcases (show p=3 ∨ q=3 by omega) with rfl | rfl <;> norm_num at hg <;> omega
  have ht : ¬ 3^2 ∣ m := by
    intro hd
    have he := (Pair.big_square h) Nat.prime_three hd
    have hh := (Pair.no_gap_two h) Nat.prime_three hd (by decide)
    have hp3 : p=3 := by omega
    subst p
    norm_num at hg hd
    omega
  have := (Pair.no_three_single h) hm ht
  omega

lemma Pair.cop (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : Nat.Coprime (p^2*q) m := by
  have hl := (Pair.large h)
  have hg := h.2.2.2.2.1
  have f : ∀ u, Nat.Prime u → 5 ≤ u → u ∣ p^2*q → Nat.Coprime u m := by
    intro u hu hu5 hd
    apply hu.coprime_iff_not_dvd.mpr
    intro hm
    have hd' : u ∣ 12 := by
      rcases hg with he|he
      · exact (Nat.dvd_add_iff_right hd).mpr (by rwa [he])
      · exact (Nat.dvd_add_iff_right hm).mpr (by rwa [he])
    rcases hu.dvd_mul.mp (show u∣2^2*3 from hd') with h'|h'
    · have := Nat.le_of_dvd (by decide : 0<2) (hu.dvd_of_dvd_pow h')
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) h'
      omega
  exact Nat.coprime_mul_iff_left.mpr
    ⟨(f p h.1 hl.1 ((dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right _ _))).pow_left 2,
     f q h.2.1 hl.2 (dvd_mul_left _ _)⟩

lemma Pair.square_gt (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hd : r^2 ∣ m) : p+2 ≤ r := by
  have hm := (dvd_pow_self r (by decide : (2:ℕ)≠0)).trans hd
  have ho := Nat.odd_iff.mp (Pair.odd_m h)
  have hr' : Odd r := Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left (by
    rintro rfl
    omega))
  have hpne : p ≠ r := by
    rintro rfl
    exact (h.1.coprime_iff_not_dvd.mp ((Nat.coprime_mul_iff_left.mp (Pair.cop h)).1.of_dvd_left
      (dvd_pow_self _ (by decide : 2≠0)))) hm
  have := Nat.odd_iff.mp (Pair.odd_p h)
  have := Nat.odd_iff.mp hr'
  have := (Pair.big_square h) hr hd
  have := (Pair.no_gap_two h) hr hd hr'
  omega

lemma Pair.cap (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {d : ℕ} (hm : d ∣ m) (ht : d ∣ m.totient) :
    d < p^3 := by
  have hd := (Pair.divisor h) hm ht
  have hp : (5:ℤ)≤p := by exact_mod_cast (Pair.large h).1
  have hs : (12:ℤ)<(p:ℤ)^2 := by nlinarith
  have hb : (p:ℤ)^2*(p-1) > 12 := by nlinarith
  have hg := (Pair.gap h)
  have ht' : (0:ℤ) < (p:ℤ)^2*(p-1)-((m:ℤ)-p^2*q) := by omega
  have he := Int.le_of_dvd ht' hd
  have he' : (d:ℤ) < (p:ℤ)^3 := by rcases hg with hg|hg <;> linarith only [he,hs,hg]
  exact_mod_cast he'

lemma split_repeat {n : ℕ} (hn : ¬ Squarefree n) :
    ∃ r b : ℕ, r.Prime ∧ r ∣ b ∧ n=r*b := by
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨r,hr,u,rfl⟩ := hn
  exact ⟨r,r*u,hr,dvd_mul_right _ _,mul_assoc _ _ _⟩

lemma square_dvd {b : ℕ} (hd : r ∣ b) : r^2 ∣ r*b := by
  rw [pow_two]
  exact Nat.mul_dvd_mul_left r hd

lemma Pair.squarefree_remainder {s c : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime)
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

lemma strip_sf {v : ℕ} (h : Squarefree (r*v)) (hr : r.Prime) :
    Squarefree v ∧ r.Coprime v := by
  refine ⟨h.squarefree_of_dvd (dvd_mul_left _ _),hr.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  exact Nat.squarefree_iff_prime_squarefree.mp h _ hr (Nat.mul_dvd_mul_left r hd)

lemma Pair.classify (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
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

lemma Pair.tau (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : (m:ℤ)-m.totient=(p:ℤ)*(p+q-1) := by
  linarith only [(Pair.defect h)]

lemma Pair.surplus (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : (σ 1 m:ℤ)-m=(p:ℤ)^2+(p+1)*(q+1) := by
  linarith only [(Pair.defect h),(Pair.excess h)]

lemma Pair.chi (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    (m:ℤ)^2-(σ 1 m:ℤ)*m.totient =
      (p:ℤ)^4+p*q^2-p-((m:ℤ)-p^2*q)*(2*p+q+1) := by
  rw [show (σ 1 m:ℤ)=m+((p:ℤ)^2+(p+1)*(q+1)) by linarith only [(Pair.surplus h)],
    show (m.totient:ℤ)=m-(p:ℤ)*(p+q-1) by linarith only [(Pair.defect h)]]
  ring

lemma Pair.min_info (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    Nat.Prime m.minFac ∧ 5 ≤ m.minFac ∧ Odd m.minFac ∧ m.minFac ≠ p ∧
    m.minFac ≠ q ∧ (m.minFac:ℤ)^5 ≤ m ∧
    (m:ℤ) ≤ (m.minFac:ℤ)*(p:ℤ)*(p+q-1) := by
  have hl := h.2.2.2.1
  have hz := (Pair.nonzero h)
  have hpr := Nat.minFac_prime (show m ≠ 1 by rintro rfl; simp at hl)
  have hd := m.minFac_dvd
  have hr2 := hpr.two_le
  have hro : Odd m.minFac := by
    rcases hpr.eq_two_or_odd with he|he
    · rw [he] at hd
      have := Nat.odd_iff.mp (Pair.odd_m h)
      omega
    exact Nat.odd_iff.mpr he
  have hnr : ¬m.minFac ∣ p^2*q :=
    hpr.coprime_iff_not_dvd.mp ((Pair.cop h).symm.of_dvd_left hd)
  have hr5 : 5 ≤ m.minFac := by
    by_contra! hh
    have := Nat.odd_iff.mp hro
    have he : m.minFac=3 := by omega
    rw [he] at hd hnr
    have := h.2.2.2.2.1
    omega
  refine ⟨hpr,hr5,hro,fun he => hnr (by
    rw [he];exact (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_right _ _)),
    fun he => hnr (by rw [he];exact dvd_mul_left _ _),?_,?_⟩
  · have hlow : ∀ l : List ℕ, (∀ t ∈ l, m.minFac≤t) → m.minFac^l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hh
        rw [List.length_cons,List.prod_cons,pow_succ,mul_comm]
        exact Nat.mul_le_mul (hh a (by simp)) (ih fun t ht => hh t (by simp [ht]))
    have H := hlow m.primeFactorsList (fun t ht =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ht).two_le
        (Nat.dvd_of_mem_primeFactorsList ht))
    rw [Nat.prod_primeFactorsList hz] at H
    exact_mod_cast (Nat.pow_le_pow_right hpr.pos hl).trans H
  · obtain ⟨v,hv⟩ := hd
    have H : (m:ℤ) ≤ (m.minFac:ℤ)*((m:ℤ)-m.totient) := by
      by_cases hd' : m.minFac^2 ∣ m
      · exact (square_moments hz hpr hd').1
      have hnd : ¬m.minFac ∣ v := fun hh => hd' ((square_dvd hh).trans (dvd_of_eq hv.symm))
      have hφ : m.totient=(m.minFac-1)*v.totient := by
        simpa only [← hv] using Nat.totient_mul_of_prime_of_not_dvd hpr hnd
      have hle := Nat.mul_le_mul_left (m.minFac-1) (Nat.totient_le v)
      rw [← hφ] at hle
      zify [hpr.pos] at hv hle
      linarith only [hv, mul_le_mul_of_nonneg_left hle (by positivity : (0:ℤ)≤ m.minFac),
        congrArg (fun z : ℤ => (m.minFac:ℤ)*z) hv]
    rwa [(Pair.tau h),←mul_assoc] at H

lemma min_right (p q r m : ℤ) (hp : 5≤p) (hr : 5≤r)
    (hl : r^5 ≤ m) (hG : p^2*q-12 ≤ m)
    (ht : m≤r*p*(p+q-1)) (hpr : r+2 ≤ p) (hqr : r+2 ≤ q) : False := by
  have h1 : 2*p ≤ r^2+r+2 := by
    have hh := mul_le_mul_of_nonneg_left hqr (show 0 ≤ p*(p-r) by
      exact mul_nonneg (by omega) (by omega))
    by_contra! hn
    have hh' : r^2+r+3 ≤ 2*p := by omega
    nlinarith only [hh,ht,hG,hp,mul_le_mul_of_nonneg_left hh' (by omega : 0≤p)]
  have h2 : (p-r)*r^4 ≤ p^3 := by
    apply le_of_mul_le_mul_left _ (show 0<r by omega)
    have hb : p^2*(p-1)+12 ≤ p^3 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ p-r by omega),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ p by omega),
      mul_le_mul_of_nonneg_left hG (show 0 ≤ r by omega),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ r by omega)]
  rcases le_or_gt p (2*r) with h|h
  · have h3 := pow_le_pow_left₀ (show 0≤p by omega) h 3
    linarith only [h2,h3,mul_le_mul_of_nonneg_right hpr (show 0≤r^4 by positivity),
      show 0 < r^3*(r-4) by exact mul_pos (by positivity) (by omega)]
  · have hb : 3*p < 2*r^2 := by nlinarith
    have hc := pow_lt_pow_left₀ hb (by omega) (by decide : 2≠0)
    have hd : 2*p^2 < r^4 := by nlinarith
    linarith only [h2,mul_le_mul_of_nonneg_right h.le (sq_nonneg p),
      mul_lt_mul_of_pos_left hd (show 0<p-r by omega)]

lemma min_left (p q r m χ : ℤ) (hp : 5≤p) (hq : 5≤q) (hr : 5≤r)
    (hl : r^5 ≤ m) (hS : m≤p^2*q+12) (hqr : q+2 ≤ r)
    (hχ : χ=p^4+p*q^2-p-(m-p^2*q)*(2*p+q+1))
    (hs : r*χ ≤ m*(p^2+(p+1)*(q+1))) : False := by
  have h1 : r^2 ≤ p := by
    by_contra! hh
    have h2 := pow_le_pow_left₀ (show 0≤p by omega) hh.le 2
    have h4 : 12 < r^4 := by
      have := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) hr 4
      norm_num at this
      omega
    linarith only [hl,hS,h4,mul_le_mul_of_nonneg_right h2 (show 0≤q by omega),
      mul_le_mul_of_nonneg_right hqr (by positivity : 0≤r^4)]
  have h2 : q^2+q≤p := by nlinarith
  have hp' : 30≤p := by nlinarith
  have h3 : p^4-p^2 ≤ χ := by
    have hh := mul_le_mul_of_nonneg_right hS (show 0≤2*p+q+1 by omega)
    have hh' := mul_le_mul_of_nonneg_left (show 25≤q^2 by nlinarith) (show 0≤p by omega)
    nlinarith only [hh,hh',hχ,h2,hp',hq,sq_nonneg q,sq_nonneg (p-10)]
  have h4 : q*(p^2+(p+1)*(q+1)) ≤ p^2*q+p^2+p := by
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ p+1 by omega)]
  have h5 : p^2+(p+1)*(q+1) ≤ 2*p^2 := by nlinarith
  have h6 : p^2-p-q-26 > 0 := by nlinarith
  linarith only [hs, mul_le_mul_of_nonneg_left h3 (show 0 ≤ r by omega),
    mul_le_mul_of_nonneg_right hqr (show 0 ≤ p^4-p^2 by
      nlinarith [show 1≤p^2 by nlinarith]),
    mul_le_mul_of_nonneg_right hS (show 0 ≤ p^2+(p+1)*(q+1) by positivity),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg p), h5, mul_pos (sq_pos_of_pos (show 0<p by omega)) h6]

lemma sigma_repeated {x b : ℕ} (hx : Nat.Prime x) (hb : b≠0) :
    x*σ 1 b ≤ σ 1 (x*b) := by
  rw [sigma_one_apply,sigma_one_apply,Finset.mul_sum]
  have hsub : b.divisors.image (x*·) ⊆ (x*b).divisors := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left x (Nat.mem_divisors.mp hd).1, mul_ne_zero hx.ne_zero hb⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y : ℕ => y) hsub
    (by intros;omega)
  rw [Finset.sum_image (fun a _ c _ he => Nat.eq_of_mul_eq_mul_left hx.pos he)] at hs
  exact hs

lemma prod_upper {a n : ℕ} (hn : n ≠ 0) (ha : ∀ t, Nat.Prime t → t ∣ n → a ≤ t) :
    (a:ℤ)*((n:ℤ)^2-(σ 1 n:ℤ)*n.totient) ≤ (n:ℤ)*((σ 1 n:ℤ)-n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact (sf_moments h ha).2.1
    obtain ⟨x,v,hx,hd,rfl⟩ := split_repeat h
    have hv : 0 < v := by by_contra! hh;simp [show v=0 by omega] at hn
    have H := ih v (by nlinarith [hx.two_le]) hv.ne'
      (fun t ht hd' => ha _ ht (hd'.trans (dvd_mul_left _ _)))
    have ht := sigma_repeated hx hv.ne'
    zify at ht
    rw [Nat.totient_mul_of_prime_of_dvd hx hd]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (x:ℤ)),
      mul_le_mul_of_nonneg_left ht
        (show 0 ≤ (a:ℤ)*x*v.totient + x*(v:ℤ) by positivity)]

lemma Pair.bounds (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : p+2 ≤ m.minFac ∧ p^3 ≤ q := by
  obtain ⟨_,hr,ho,hp,hq,hl,ht⟩ := (Pair.min_info h)
  have hpo := Nat.odd_iff.mp (Pair.odd_p h)
  have hqo := Nat.odd_iff.mp (Pair.odd_q h)
  have hro := Nat.odd_iff.mp ho
  have hG : (p:ℤ)^2*q-12 ≤ m := by rcases (Pair.gap h) with h'|h' <;> omega
  have hS : (m:ℤ)≤(p:ℤ)^2*q+12 := by rcases (Pair.gap h) with h'|h' <;> omega
  have ⟨hp',hq'⟩ := (Pair.large h)
  have hpr : (p:ℤ)+2 ≤ m.minFac := by
    by_contra! h'
    have h' : (m.minFac:ℤ)+2 ≤ p := by omega
    rcases (show (q:ℤ)+2 ≤ m.minFac ∨ (m.minFac:ℤ)+2 ≤ q by omega) with h''|h''
    · have hb := prod_upper (Pair.nonzero h) (fun _ ht hd => Nat.minFac_le_of_dvd ht.two_le hd)
      rw [(Pair.surplus h)] at hb
      exact min_left p q m.minFac m _ (by omega) (by omega) (by omega) hl hS h'' (Pair.chi h) hb
    · exact min_right p q m.minFac m (by omega) (by omega) hl hG ht h' h''
  refine ⟨by omega,?_⟩
  have hp0 : 0 < (p:ℤ) := by omega
  have hh := pow_le_pow_left₀ (by positivity) hpr 5
  have hh' : (12:ℤ) < ((p:ℤ)+2)^5-p^5 := by
    linarith [show (0:ℤ) < (p:ℤ)^2 by positivity,show (0:ℤ)<(p:ℤ)^3 by positivity,
      show (0:ℤ) < (p:ℤ)^4 by positivity]
  suffices hpp : (p:ℤ)^3 ≤ q by exact_mod_cast hpp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp0)
  linarith only [hh,hh',hl,hS]

lemma Pair.large_q (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : p^3 ≤ q := (Pair.bounds h).2

lemma Pair.min_large (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {v : ℕ} (hv : v ∣ m) :
    ∀ t, Nat.Prime t → t ∣ v → p+2 ≤ t := by
  intro t ht hd
  exact (Pair.bounds h).1.trans (Nat.minFac_le_of_dvd ht.two_le (hd.trans hv))

lemma Pair.count_divisor (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {c : ℕ}
    (ht : c ∣ m.totient) (hs : c ∣ σ 1 m) :
    (c:ℤ) ∣ 2*(p:ℤ)^4-2*p-((m:ℤ)-p^2*q)*(2*p+1) := by
  have hd : (c:ℤ) ∣ (p:ℤ)*(p-1)*(σ 1 m:ℤ)-(p^2+p+1)*m.totient :=
    dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hs : (c:ℤ) ∣ σ 1 m) _)
      (dvd_mul_of_dvd_right (by exact_mod_cast ht : (c:ℤ) ∣ m.totient) _)
  rw [show (σ 1 m:ℤ)=m+((p:ℤ)^2+(p+1)*(q+1)) by linarith only [(Pair.surplus h)],
    show (m.totient:ℤ)=m-(p:ℤ)*(p+q-1) by linarith only [(Pair.defect h)]] at hd
  convert hd using 1
  ring

lemma Pair.count_le (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {c : ℕ} (ht : c ∣ m.totient) (hs : c ∣ σ 1 m) :
    c < 3*p^4 := by
  have hp : (5:ℤ)≤p := by exact_mod_cast (Pair.large h).1
  have hh : 26*(p:ℤ)+12 < (p:ℤ)^4 := by
    have h1 : (25:ℤ)≤(p:ℤ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (p:ℤ)),sq_nonneg ((p:ℤ)-3)]
  have hL : (0:ℤ)<2*(p:ℤ)^4-2*p-((m:ℤ)-p^2*q)*(2*p+1) := by
    have hG : (m:ℤ) - p^2*q ≤ 12 := by rcases (Pair.gap h) with h'|h' <;> omega
    linarith only [hh,hp,mul_le_mul_of_nonneg_right hG (show 0≤2*(p:ℤ)+1 by omega)]
  have H := Int.le_of_dvd hL ((Pair.count_divisor h) ht hs)
  have hG : (-12:ℤ) ≤ (m:ℤ)-p^2*q := by rcases (Pair.gap h) with h'|h' <;> omega
  have hh' : (c:ℤ)<3*(p:ℤ)^4 := by
    linarith only [hh,hp,H,mul_le_mul_of_nonneg_right hG (show 0≤2*(p:ℤ)+1 by omega)]
  exact_mod_cast hh'

lemma Pair.strict_chi (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    (p:ℤ)*((m:ℤ)^2-(σ 1 m:ℤ)*m.totient) < ((m:ℤ)-m.totient)^2 := by
  by_contra! hle
  have hp : (5:ℤ)≤p := by exact_mod_cast (Pair.large h).1
  have hq : (p:ℤ)^3≤q := by exact_mod_cast (Pair.large_q h)
  rw [(Pair.tau h),(Pair.chi h)] at hle
  have h3 : (p:ℤ)^2-2*p-12 ≥ 0 := by nlinarith
  have h4 := mul_nonneg h3 (show 0≤(p:ℤ)*q by positivity)
  have h5 := mul_le_mul_of_nonneg_left hq (show 0≤(p:ℤ)^3 by positivity)
  have h6 : (p:ℤ)^3≥100 := by
    have := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) hp 3
    norm_num at this
    omega
  have hG : (-12:ℤ) ≤ (m:ℤ)-p^2*q := by rcases (Pair.gap h) with h'|h' <;> omega
  have h7 := mul_le_mul_of_nonneg_right hG (show 0 ≤ (p:ℤ)*(2*p+q+1) by positivity)
  have h8 := mul_nonneg (show 0≤(p:ℤ)-2 by omega) (show 0≤(p:ℤ)^5 by positivity)
  linarith only [hle,h4,h5,h7,h8,mul_le_mul_of_nonneg_right h6 (sq_nonneg (p:ℤ)),
    sq_nonneg ((p:ℤ)*(p-1)),show (p:ℤ)≤(p:ℤ)^2 by nlinarith,
    show (0:ℤ)<(p:ℤ)^2 by positivity]

lemma Pair.length_lower (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hs : Squarefree m) :
    p < m.primeFactorsList.length := by
  obtain ⟨h1,_,h2⟩ := sf_moments (a:=0) hs (fun _ _ _ => Nat.zero_le _)
  by_contra! hh
  exact (not_le_of_gt (Pair.strict_chi h)) (h1.trans (mul_le_mul_of_nonneg_right
    (show (m.primeFactorsList.length:ℤ)≤p by exact_mod_cast hh) h2))

lemma pow_dominates {n : ℕ} (hn : 17 ≤ n) : 3*n^4 < 2^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 17*(k+1)≤18*k := by omega
    have h2 := Nat.pow_le_pow_left h1 4
    rw [mul_pow,mul_pow] at h2
    rw [pow_succ 2 (k+1)]
    norm_num at h2
    omega

lemma Pair.sf_few (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hs : Squarefree m) :
    p=7 ∧ m=p^2*q+12 ∧ (m.primeFactorsList.length=8 ∨ m.primeFactorsList.length=9) := by
  obtain ⟨ht,hu⟩ := sf_two hs (Pair.odd_m h)
  have h1 := (Pair.length_lower h) hs
  have h2 := (Pair.count_le h) ht hu
  have hp : p<17 := by
    by_contra! hh
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) h1))
      (h2.trans (pow_dominates hh))
  have h3 := (Pair.count_divisor h) ht hu
  have h4 : (2:ℤ)^(p+1) ∣ 2*(p:ℤ)^4-2*p-((m:ℤ)-p^2*q)*(2*p+1) :=
    (pow_dvd_pow 2 (show p+1≤ m.primeFactorsList.length from h1)).trans (by simpa using h3)
  have h5 : p=7 ∧ m=p^2*q+12 := by
    have hp' := (Pair.large h).1
    rcases (Pair.gap h) with he|he
    · rw [← he] at h4
      ring_nf at h4
      interval_cases p <;> omega
    · rw [show (m:ℤ)=(p:ℤ)^2*q-12 by omega] at h4
      ring_nf at h4
      interval_cases p <;> omega
  obtain ⟨rfl,he⟩ := h5
  refine ⟨rfl,he,?_⟩
  by_contra! hn
  have hh : (2:ℤ)^10 ∣ 2*(7:ℤ)^4-2*7-((m:ℤ)-7^2*q)*(2*7+1) :=
    (pow_dvd_pow 2 (show 10≤ m.primeFactorsList.length by omega)).trans (by simpa using h3)
  rw [he] at hh
  push_cast at hh
  ring_nf at hh
  norm_num at hh

lemma Pair.seven (h : (7:ℕ).Prime ∧ q.Prime ∧ (7:ℕ) ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      ((7:ℕ)^2*q+12=m ∨ m+12=(7:ℕ)^2*q) ∧ m.totient+(7:ℕ)*((7:ℕ)+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*(7:ℕ)+1) (hs : Squarefree m) :
    m=49*q+12 ∧ m.totient+30=42*q ∧ σ 1 m=57*q+69 ∧
      (m.primeFactorsList.length=8 ∨ m.primeFactorsList.length=9) := by
  obtain ⟨_,he,hl⟩ := (Pair.sf_few h) hs
  have ht := h.2.2.2.2.2.1
  have hu := h.2.2.2.2.2.2
  norm_num at he ht hu
  omega

lemma small_poly (r : ℕ) (q : ℤ) (hq : 343 ≤ q) (hr : Nat.Prime r) (hr5 : 5 ≤ r)
    (h4 : ((r:ℤ)+1)*((r-1)*(49*q+12)-r*(42*q-30))^2 ≤
      8*((r-1)^2*(r+1)*(49*q+12)^2-r^2*(r-1)*(57*q+69)*(42*q-30))) :
    29 ≤ r := by
  by_contra! hh
  have H : ∀ r : Fin 29, 5 ≤ r.val → Nat.Prime r.val →
      r.val=5 ∨ r.val=7 ∨ r.val=11 ∨ r.val=13 ∨ r.val=17 ∨ r.val=19 ∨ r.val=23 := by decide
  have hx : r=5 ∨ r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 := H ⟨r,hh⟩ hr5 hr
  have hq2 : 343^2 ≤ q^2 := by nlinarith
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    push_cast at h4 <;> linarith only [h4,hq,hq2]

lemma Pair.big_min (h : (7:ℕ).Prime ∧ q.Prime ∧ (7:ℕ) ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      ((7:ℕ)^2*q+12=m ∨ m+12=(7:ℕ)^2*q) ∧ m.totient+(7:ℕ)*((7:ℕ)+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*(7:ℕ)+1) (hs : Squarefree m) : 29 ≤ m.minFac := by
  obtain ⟨hm,hp,hσ,hl⟩ := (Pair.seven h) hs
  obtain ⟨hr,hr5,_⟩ := (Pair.min_info h)
  suffices he : ∀ r : ℕ, Nat.Prime r → 5 ≤ r → r ∣ m → 29 ≤ r from
    he _ hr hr5 m.minFac_dvd
  rintro r hr hr5 ⟨v,he⟩
  have hv : v≠0 := by rintro rfl;exact (Pair.nonzero h) (by simp [he])
  have hq := (Pair.large_q h)
  rw [he] at hs
  obtain ⟨hvs,hc⟩ := strip_sf hs hr
  have ht := (Nat.perm_primeFactorsList_mul hr.ne_zero hv).length_eq
  rw [← he, Nat.primeFactorsList_prime hr,List.length_append,List.length_singleton] at ht
  have hrσ : σ 1 r=r+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hr
  have ht' : m.totient=(r-1)*v.totient := by rw [he, Nat.totient_mul hc,Nat.totient_prime hr]
  have hu' : σ 1 m=(r+1)*σ 1 v := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime hc,hrσ]
  obtain ⟨h1,_,h2⟩ := sf_moments (a:=0) hvs (by intros;omega)
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (show (v.primeFactorsList.length:ℤ) ≤ 8 by omega) h2)
  zify [hr.pos] at he hm hp hσ ht' hu'
  have h4 : ((r:ℤ)+1)*((r-1)*(49*(q:ℤ)+12)-r*(42*(q:ℤ)-30))^2 ≤
      8*((r-1)^2*(r+1)*(49*(q:ℤ)+12)^2-r^2*(r-1)*(57*(q:ℤ)+69)*(42*(q:ℤ)-30)) := by
    rw [show 42*(q:ℤ)-30=(r-1)*v.totient by linarith only [ht',hp],
      show 57*(q:ℤ)+69=(r+1)*(σ 1 v:ℤ) by linarith only [hu',hσ],
      show 49*(q:ℤ)+12=r*(v:ℤ) by linarith only [he,hm]]
    linarith only [mul_le_mul_of_nonneg_left h3
      (show 0≤(r:ℤ)^2*(r-1)^2*(r+1) by positivity)]
  exact small_poly r q (by exact_mod_cast hq) hr hr5 h4

lemma prod_divisibility (s : Finset ℕ) (a b : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (F : ℕ → ℕ) (h : ∀ x ∈ s, a*(if P x then b else 1) ∣ F x) :
    a^s.card*b^(s.filter P).card ∣ ∏ x ∈ s,F x := by
  rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ h

lemma Pair.filter_four (h : (7:ℕ).Prime ∧ q.Prime ∧ (7:ℕ) ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      ((7:ℕ)^2*q+12=m ∨ m+12=(7:ℕ)^2*q) ∧ m.totient+(7:ℕ)*((7:ℕ)+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*(7:ℕ)+1) (hs : Squarefree m) :
    8 ≤ m.primeFactors.card ∧
    m.primeFactors.card+(m.primeFactors.filter (fun x => x%4=1)).card ≤ 9 := by
  obtain ⟨hm,hp,hσ,hl⟩ := (Pair.seven h) hs
  rw [← List.toFinset_card_of_nodup hs.nodup_primeFactorsList,Nat.toFinset_factors] at hl
  have ho : ∀ x ∈ m.primeFactors, x%2=1 := by
    intro x hx
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hx
    apply hr.mod_two_eq_one_iff_ne_two.mpr
    rintro rfl
    have := Nat.odd_iff.mp (Pair.odd_m h)
    omega
  have hdφ : 2^(m.primeFactors.card+(m.primeFactors.filter (fun x => x%4=1)).card) ∣
      m.totient := by
    rw [(sf_products hs).1,pow_add]
    apply prod_divisibility
    intro x hx
    have := ho x hx
    split <;> omega
  have hdσ : 2^(m.primeFactors.card+(m.primeFactors.filter (fun x => x%4=3)).card) ∣
      σ 1 m := by
    rw [(sf_products hs).2,pow_add]
    apply prod_divisibility
    intro x hx
    have := ho x hx
    split <;> omega
  have hh : 2^8 ∣ σ 1 m := (pow_dvd_pow 2 (by omega)).trans hdσ
  have h3 : m%4=3 := by norm_num at hh;omega
  have hc : 0 < (m.primeFactors.filter (fun x => x%4=3)).card := by
    apply Finset.card_pos.mpr
    by_contra hb
    have ht : (∏ x ∈ m.primeFactors,x) ≡ (∏ _x ∈ m.primeFactors,1) [MOD 4] := by
      apply Nat.ModEq.prod
      intro x hx
      have hh' : x%4≠3 := fun he =>
        hb ⟨x, Finset.mem_filter.mpr ⟨hx,he⟩⟩
      have := ho x hx
      change x%4=1%4
      omega
    rw [Nat.prod_primeFactors_of_squarefree hs, Finset.prod_const_one] at ht
    change m%4=1%4 at ht
    omega
  have hd : 512 ∣ σ 1 m := (pow_dvd_pow 2 (show 9≤_ by omega)).trans hdσ
  refine ⟨by omega,?_⟩
  by_contra! he
  have h1024 : 1024 ∣ m.totient := (pow_dvd_pow 2 (show 10≤_ by omega)).trans hdφ
  omega

lemma Pair.filter_three (h : (7:ℕ).Prime ∧ q.Prime ∧ (7:ℕ) ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      ((7:ℕ)^2*q+12=m ∨ m+12=(7:ℕ)^2*q) ∧ m.totient+(7:ℕ)*((7:ℕ)+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*(7:ℕ)+1) (hs : Squarefree m) :
    ∃ z : ℕ, (z=1 ∨ z=2) ∧ (m.primeFactors.filter (fun x => x%3≠z)).card ≤ 1 := by
  obtain ⟨_,hp,hσ,_⟩ := (Pair.seven h) hs
  have ho : ∀ x ∈ m.primeFactors, x%3≠0 := by
    intro x hx
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hx
    have h29 := (Pair.big_min h) hs
    have hl := Nat.minFac_le_of_dvd hr.two_le hd
    intro hx'
    have := (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero hx' : 3∣x)
    omega
  by_cases ht : 9 ∣ m.totient
  · refine ⟨1,Or.inl rfl,?_⟩
    by_contra! hh
    have hD : 9 ∣ σ 1 m := by
      rw [(sf_products hs).2]
      refine dvd_trans (pow_dvd_pow 3 (show 2≤_ from hh)) ?_
      simpa only [one_pow,one_mul] using prod_divisibility m.primeFactors 1 3
        (fun x => x%3≠1) (fun x => x+1) (by
          intro x hx
          have := ho x hx
          split <;> omega)
    omega
  · refine ⟨2,Or.inr rfl,?_⟩
    by_contra! hh
    apply ht
    rw [(sf_products hs).1]
    refine dvd_trans (pow_dvd_pow 3 (show 2≤_ from hh)) ?_
    simpa only [one_pow,one_mul] using prod_divisibility m.primeFactors 1 3
      (fun x => x%3≠2) (fun x => x-1) (by
        intro x hx
        have := ho x hx
        split <;> omega)

/-- Two short certificates for the loss at primes below 143, according
to the majority residue class modulo 3. All entries use denominator 10000. -/
lemma ratio_cert (z : ℕ) (hz : z=1 ∨ z=2) :
    ∃ (d : ℕ → ℕ) (E : Finset ℕ),
      (∀ x, x ∉ E → d x=10000) ∧
      (∀ x ∈ E, d x ≤ 10000) ∧
      939*10000^E.card ≤ 1000*∏ x ∈ E,d x ∧
      (∀ x : Fin 143, Nat.Prime x.val → 29 ≤ x.val →
        x.val*993*(if x.val%3≠z then 985 else 1000)*(if x.val%4=1 then 982 else 1000)*d x.val
          ≤ (x.val-1)*10000000000000) := by
  rcases hz with rfl|rfl
  · let E : Finset ℕ := {31,37,43,67,79,103,127,139}
    let d (x : ℕ) := if x=31 then 9745 else
      if x=37 then 9977 else
      if x=43 then 9836 else
      if x=67 then 9920 else
      if x=79 then 9943 else
      if x=103 then 9972 else
      if x=127 then 9991 else
      if x=139 then 9998 else 10000
    refine ⟨d,E,?_,?_,?_,?_⟩
    · intro x hx
      simp only [E,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [d,hx]
    · decide +revert
    · decide +revert
    · decide +revert
  · let E : Finset ℕ := {29,31,43,47,59,71,83,107,131}
    let d (x : ℕ) := if x=29 then 9901 else
      if x=31 then 9894 else
      if x=43 then 9986 else
      if x=47 then 9856 else
      if x=59 then 9899 else
      if x=71 then 9928 else
      if x=83 then 9949 else
      if x=107 then 9976 else
      if x=131 then 9993 else 10000
    refine ⟨d,E,?_,?_,?_,?_⟩
    · intro x hx
      simp only [E,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [d,hx]
    · decide +revert
    · decide +revert
    · decide +revert
lemma ratio_bound (s : Finset ℕ) (z : ℕ) (hz : z=1 ∨ z=2)
    (hp : ∀ x ∈ s, Nat.Prime x ∧ 29 ≤ x)
    (h8 : 8 ≤ s.card) (h4 : s.card+(s.filter fun x => x%4=1).card ≤ 9)
    (h3 : (s.filter fun x => x%3≠z).card ≤ 1) :
    6*(∏ x ∈ s,x) < 7*(∏ x ∈ s,(x-1)) := by
  obtain ⟨d,E,hd,hE,hP,hsmall⟩ := ratio_cert z hz
  let D (x : ℕ) := (d x:ℚ)/10000
  have hd' (x : ℕ) : d x≤10000 := by
    by_cases hx : x∈E
    · exact hE _ hx
    exact (hd _ hx).le
  have hprod : (939:ℚ)/1000 ≤ ∏ x ∈ s, D x := by
    have hl : (939:ℚ)/1000 ≤ ∏ x ∈ E,D x := by
      unfold D
      rw [Finset.prod_div_distrib, Finset.prod_const]
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      rw [mul_comm _ (1000:ℚ)]
      exact_mod_cast hP
    have h' : ∏ x ∈ E,D x ≤ ∏ x ∈ s ∩ E,D x := by
      apply Finset.prod_le_prod_of_subset_of_le_one (Finset.inter_subset_right)
      · intro x hx
        dsimp [D]
        positivity
      intro x hx _
      dsimp [D]
      rw [div_le_one (by decide : (0:ℚ)<10000)]
      exact_mod_cast hE x hx
    apply (hl.trans h').trans
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_left)
      (fun x _ => by unfold D;positivity) (fun x hx hx' => by
        have hx'' : x ∉ E := fun h => hx' (Finset.mem_inter.mpr ⟨hx,h⟩)
        norm_num [D,hd _ hx''])
  let F (x : ℕ) := if x%3≠z then (985:ℚ)/1000 else 1
  let G (x : ℕ) := if x%4=1 then (982:ℚ)/1000 else 1
  have hFG : ∀ x ∈ s, (x:ℚ)*(993/1000)*F x*G x*D x ≤ ↑(x-1:ℕ) := by
    intro x hx
    obtain ⟨hpr,h29⟩ := hp _ hx
    have hh : x*993*(if x%3≠z then 985 else 1000)*(if x%4=1 then 982 else 1000)*d x
        ≤ (x-1)*10000000000000 := by
      rcases lt_or_ge x 143 with hl|hl
      · exact hsmall ⟨x,hl⟩ hpr h29
      have h := Nat.mul_le_mul_left x (hd' x)
      split <;> split <;> zify [show 1≤x by omega] at h hl ⊢ <;> linarith only [h,hl]
    dsimp [F,G,D]
    split_ifs at hh ⊢ <;> try contradiction
    all_goals qify at hh ⊢; linarith only [hh]
  have hsum := Finset.prod_le_prod (s:=s) (f := fun x : ℕ => (x:ℚ)*(993/1000)*F x*G x*D x)
    (g := fun x : ℕ => (↑(x-1:ℕ):ℚ)) (by
      intro x hx
      dsimp [F,G,D]
      split_ifs <;> positivity) hFG
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_mul_distrib,Finset.prod_const] at hsum
  have hF : ∏ x ∈ s,F x=((985:ℚ)/1000)^(s.filter fun x => x%3≠z).card := by
    rw [← Finset.prod_const,Finset.prod_filter]
  have hG : ∏ x ∈ s,G x=((982:ℚ)/1000)^(s.filter fun x => x%4=1).card := by
    rw [← Finset.prod_const,Finset.prod_filter]
  rw [hF,hG] at hsum
  have hc : (6:ℚ)/7 < ((993:ℚ)/1000)^s.card *
      ((985:ℚ)/1000)^(s.filter fun x => x%3≠z).card *
      ((982:ℚ)/1000)^(s.filter fun x => x%4=1).card * (939/1000) := by
    have h1 : s.card=8 ∨ s.card=9 := by omega
    have h2 : (s.filter fun x => x%4=1).card=0 ∨ (s.filter fun x => x%4=1).card=1 := by omega
    have h3' : (s.filter fun x => x%3≠z).card=0 ∨ (s.filter fun x => x%3≠z).card=1 := by omega
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3' with h3'|h3' <;>
      first | omega | (rw [h1,h2,h3']; norm_num)
  have ht := hc.trans_le (mul_le_mul_of_nonneg_left hprod (by positivity))
  have hv := mul_lt_mul_of_pos_left ht (show (0:ℚ)<∏ x ∈ s,(x:ℚ) by
    exact Finset.prod_pos (fun x hx => by have := (hp x hx).2;exact_mod_cast (show 0<x by omega)))
  have hh : (6:ℚ)*(∏ x ∈ s,(x:ℚ)) < 7*(∏ x ∈ s,(↑(x-1:ℕ):ℚ)) := by
    linarith only [hv,hsum]
  qify
  exact hh

lemma Pair.no_squarefree {p q m : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) : ¬ Squarefree m := by
  intro hs
  obtain ⟨rfl,_⟩ := (Pair.sf_few h) hs
  obtain ⟨hm,hp,_⟩ := (Pair.seven h) hs
  obtain ⟨h8,h4⟩ := (Pair.filter_four h) hs
  obtain ⟨z,hz,h3⟩ := (Pair.filter_three h) hs
  have H : ∀ x∈ m.primeFactors, Nat.Prime x ∧ 29 ≤ x := by
    intro x hx
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hx
    exact ⟨hr,((Pair.big_min h) hs).trans (Nat.minFac_le_of_dvd hr.two_le hd)⟩
  have he := ratio_bound _ z hz H h8 h4 h3
  rw [Nat.prod_primeFactors_of_squarefree hs, ← (sf_products hs).1] at he
  omega

lemma Pair.strict_defect (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) :
    (m:ℤ)<(p:ℤ)*((m:ℤ)-m.totient) := by
  have hp : (5:ℤ)≤p := by exact_mod_cast (Pair.large h).1
  have hh : 12 < (p:ℤ)^2*(p-1) := by nlinarith [show 25≤(p:ℤ)^2 by nlinarith]
  have hG : (m:ℤ) ≤ (p:ℤ)^2*q+12 := by rcases (Pair.gap h) with h'|h' <;> omega
  rw [(Pair.tau h)]
  linarith only [hh,hG]

lemma slope (p r c v D Z k : ℤ) (hp : 1<p) (hr : p<r) (hc : r≤c)
    (hv : 0<v) (hk : 0<k)
    (h0 : r*v < p*(v+(r-1)*D))
    (h1 : p*(v^2+(c*r^2-1)*Z) < c*(v+(r-1)*D)^2)
    (h2 : D^2≤k*Z) :
    p*(c*r^2-1)*(r-p)^2 < k*(c*r^2-p^3)*(r-1)^2 := by
  have hp' : 0<p := by omega
  have hr' : 1<r := by omega
  have hc' : 1<c := by omega
  have hd : 0 < p*((r-1)*D)-(r-p)*v := by linarith
  have hD : 0 < D := by
    by_contra! hh
    linarith only [h0, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p*(r-1) by
      exact mul_nonneg hp'.le (by omega)) hh, mul_lt_mul_of_pos_right hr hv]
  have hcz : 0<c*r^2-1 := by nlinarith [show 1<r^2 by nlinarith]
  have he : 0 < c*(r+(r-p))-p^2 := by nlinarith
  have h3 := mul_pos hd (show 0 < (c*(r+(r-p))-p^2)*((r-1)*D)+(r-p)*(c-p)*v by
    have : 0 < r-1 := by omega
    have : 0 < c-p := by omega
    have : 0 < r-p := by omega
    positivity)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  have h4 := mul_lt_mul_of_pos_left h1 (show 0 < k*(r-p)^2 by
    have : 0<r-p := by omega
    positivity)
  linarith only [h4,mul_pos hk h3,mul_le_mul_of_nonneg_left h2
    (show 0≤p*(c*r^2-1)*(r-p)^2 by positivity)]

lemma Pair.slope_bound {v c : ℕ} (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1)
    (hr : p<r) (hc : r≤c) (hv : 1<v) (hs : Squarefree v)
    (he : m=c*r*v)
    (hf : m.totient=c*(r-1)*v.totient)
    (hu : σ 1 m*m.totient+c*(σ 1 v*v.totient)=(c*r)^2*(σ 1 v*v.totient)) :
    (p:ℤ)*(c*r^2-1)*(r-p)^2 <
      (v.primeFactorsList.length:ℤ)*(c*r^2-p^3)*(r-1)^2 := by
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

lemma Pair.small_gap (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {a : ℕ} (hd : a ∣ m)
    (ht : a ∣ m.totient) (he : m+12=p^2*q) : a ∣ (p+2)*(p^2-3*p+6) := by
  have hp := (Pair.large h).1
  have hD := (Pair.divisor h) hd ht
  rw [show (m:ℤ)=(p:ℤ)^2*q-12 by exact eq_sub_of_add_eq (by exact_mod_cast he)] at hD
  have hh : (p:ℤ)^2*(p-1)-((p:ℤ)^2*q-12-p^2*q) = (p+2)*(p^2-3*(p:ℤ)+6) := by ring
  rw [hh] at hD
  zify [show 3*p≤p^2 by nlinarith]
  exact hD

lemma Pair.cube_sign (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hr' : p+2≤r)
    (hd : r^2 ∣ m) (ht : r^2 ∣ m.totient) : m=p^2*q+12 := by
  refine (h.2.2.2.2.1.resolve_right ?_).symm
  intro he
  have H := (Pair.small_gap h) hd ht he
  have hp := (Pair.large h).1
  by_cases hh : r ∣ p+2
  · have hx := Nat.le_of_dvd (by omega) hh
    obtain rfl : r = p+2 := by omega
    rw [pow_two] at H
    have hy := (Nat.mul_dvd_mul_iff_left (show 0 < p+2 by omega)).mp H
    have hz : p+2 ∣ 16 := by
      have hh' := Nat.dvd_sub hy (dvd_mul_right (p+2) (p-5))
      have hh'' : p^2-3*p+6 = (p+2)*(p-5)+16 := by
        zify [show 3*p ≤ p^2 by nlinarith, hp]
        ring
      rwa [hh'', Nat.add_sub_cancel_left] at hh'
    have := hr.dvd_of_dvd_pow (show p+2 ∣ 2^4 from hz)
    exact (by omega : ¬p+2≤2) (Nat.le_of_dvd (by decide : 0<2) this)
  have hc := (hr.coprime_iff_not_dvd.mpr hh).pow_left 2
  have hx := Nat.le_of_dvd (show 0 < p^2-3*p+6 by omega) (hc.dvd_of_dvd_mul_left H)
  nlinarith [Nat.sub_add_cancel (show 3*p≤p^2 by nlinarith)]

lemma Pair.two_balance (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr' : p+2 ≤ r) (hs' : p+2 ≤ s)
    (hv : 1<v) (hm : m=(r*s)^2*v) (ht : m.totient=r*s*((r-1)*(s-1))*v.totient) :
    p*(r+s-1) < r*s := by
  have h0 := (Pair.tau h)
  have h1 : (p:ℤ)*((m:ℤ)-m.totient)-m<(p:ℤ)^3 := by
    have hp : (5:ℤ) ≤ p := by exact_mod_cast (Pair.large h).1
    have hh : (12:ℤ)<(p:ℤ)^2 := by nlinarith
    have hg : (p:ℤ)^2*q-12 ≤ m := by rcases (Pair.gap h) with h'|h' <;> omega
    rw [h0]
    linarith only [hh,hg]
  have h2 : (p:ℤ)^2 < r*(s:ℤ) := by zify at hr' hs'; nlinarith
  have h3 : (0:ℤ) < (p:ℤ)*(r*s)*(r-1)*(s-1) := by
    have hp : (0:ℤ) < p := by exact_mod_cast h.1.pos
    have hr : 0 < r := by omega
    have hs : 0 < s := by omega
    have : (0:ℤ) < r-1 := by omega
    have : (0:ℤ) < s-1 := by omega
    positivity
  have h4 : (p:ℤ)^3 ≤ (p:ℤ)*(r*s)*(r-1)*(s-1) := by
    have hr : (1:ℤ) ≤ r-1 := by omega
    have hs : (1:ℤ) ≤ s-1 := by omega
    have he : (p:ℤ)^3≤(p:ℤ)*(r*s) := by
      linarith only [mul_le_mul_of_nonneg_left h2.le (show 0≤(p:ℤ) by positivity)]
    exact he.trans ((le_mul_of_one_le_right (by positivity) hr).trans
      (le_mul_of_one_le_right (by positivity) hs))
  by_contra! hh
  have h5 : (v.totient:ℤ)+1 ≤ v := by have := Nat.totient_lt _ hv; omega
  zify [show 1≤r by omega,show 1≤ s by omega,show 1≤r+s by omega] at hm ht hh
  rw [hm,ht] at h1
  linarith only [h1,h4, mul_le_mul_of_nonneg_left hh (show 0≤(r:ℤ)*s*v by positivity),
    mul_le_mul_of_nonneg_left h5 h3.le]

-- This extends the factorization argument for the five-factor partner
-- in https://github.com/lefttosolve2/open-math-agents/pull/355072 (@para1lel).
lemma balance_sign {p r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hp : 5 ≤ p) (hrs : r < s)
    (hpr : p+2≤r) (hab : p*(r+s-1)<r*s) (hd : r*s ∣ (p+2)*(p^2-3*p+6)) : False := by
  have hpS : p+2 < s := by omega
  have sc : s ∣ p^2-3*p+6 := (hs.dvd_mul.mp ((dvd_mul_left s r).trans hd)).resolve_left
    (fun h => (not_le_of_gt hpS) (Nat.le_of_dvd (by omega) h))
  by_cases he : r ∣ p+2
  · have hs2 : 2*s ≤ p^2-3*p+6 := by
      have even : 2 ∣ p^2-3*p+6 := by
        have hh : 3*p ≤ p^2 := by nlinarith
        obtain ⟨k, hk⟩ : Even (p*(p-1)) := Nat.even_mul_pred_self p
        have : p*(p-1) = p^2-3*p+6+2*p-6 := by
          zify [show 1 ≤ p by omega,hh,show 6 ≤ p^2-3*p+6+2*p by omega]
          ring
        omega
      exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two hs).mpr (by omega)) even sc)
    have hl := Nat.le_of_dvd (show 0 < p+2 by omega) he
    have hh : 3*p ≤ p^2 := by nlinarith
    zify [hh,show 1≤r+s by omega] at hab hs2
    zify at hpr hl
    nlinarith
  · have rc : r ∣ p^2-3*p+6 := (hr.dvd_mul.mp ((dvd_mul_right r s).trans hd)).resolve_left he
    have le := Nat.le_of_dvd (show 0 < p^2-3*p+6 by omega)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hr hs).mpr hrs.ne) rc sc)
    have hh : 3*p ≤ p^2 := by nlinarith
    nlinarith [Nat.sub_add_cancel hh]

lemma Pair.two_sign (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (hpr : p+2≤r) (hps : p+2≤ s) (hab : p*(r+s-1)<r*s)
    (hm : r*s ∣ m) (ht : r*s ∣ m.totient) : m=p^2*q+12 := by
  refine (h.2.2.2.2.1.resolve_right ?_).symm
  intro he
  have hd := (Pair.small_gap h) hm ht he
  rcases lt_or_gt_of_ne hrs with h'|h'
  · exact balance_sign hr hs (Pair.large h).1 h' hpr hab hd
  · rw [add_comm r s,mul_comm r s] at hab
    rw [mul_comm r s] at hd
    exact balance_sign hs hr (Pair.large h).1 h' hps hab hd

lemma len_mul (ha : a≠0) (hv : v≠0) :
    (a*v).primeFactorsList.length = a.primeFactorsList.length+v.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hv).length_eq

lemma Pair.constraints (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) {k : ℕ} (ha : a.primeFactorsList.length=k)
    (hk : k<5) (he : m=a*v) (hs : Squarefree v) (hc : a.Coprime v) :
    1<v ∧ 5≤k+v.primeFactorsList.length ∧
    2^v.primeFactorsList.length < 3*p^4 ∧
    (2:ℤ)^v.primeFactorsList.length ∣ 2*(p:ℤ)^4-2*p-((m:ℤ)-p^2*q)*(2*p+1) := by
  have ha0 : a≠0 := by rintro rfl; exact (Pair.nonzero h) (by simp [he])
  have hl := h.2.2.2.1
  rw [he,len_mul ha0 hs.ne_zero,ha] at hl
  have hv : 1<v := by
    have := hs.ne_zero
    by_contra! hv
    obtain rfl : v=1 := by omega
    simp at hl
    omega
  have ho := (Pair.odd_m h)
  rw [he] at ho
  have hv' := (Nat.odd_mul.mp ho).2
  obtain ⟨ht,hu⟩ := sf_two hs hv'
  have hφ : 2^v.primeFactorsList.length ∣ m.totient := by
    rw [he,Nat.totient_mul hc]
    exact ht.trans (dvd_mul_left _ _)
  have hσ : 2^v.primeFactorsList.length ∣ σ 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime hc]
    exact hu.trans (dvd_mul_left _ _)
  have hd := (Pair.count_divisor h) hφ hσ
  push_cast at hd
  exact ⟨hv,hl,(Pair.count_le h) hφ hσ,hd⟩

lemma Pair.one_slope (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hr' : p+2≤r)
    (he : m=r^2*v) (hs : Squarefree v) (hc : r.Coprime v) (hv : 1<v) :
    p*r*(r-p) < v.primeFactorsList.length*(r^2+r*p+p^2) := by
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
  have hpr : (0:ℤ)<(r:ℤ)-p := by omega
  have hrz : (1:ℤ)<r := by omega
  have hd : ((r:ℤ)-1)^2*r ≤ (r:ℤ)*r^2-1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hd
    (show (0:ℤ)≤(p:ℤ)*(r-p)^2 by positivity)
  zify [show p≤r by omega]
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ)≤((r:ℤ)-1)^2*(r-p) by positivity)
  linarith only [h1,h2]

lemma Pair.cube_slope (h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1) (hr : r.Prime) (hr' : p+2≤r)
    (he : m=r^3*v) (hs : Squarefree v) (hc : r.Coprime v) (hv : 1<v) :
    p*(r-p)^2 < v.primeFactorsList.length*r^2 := by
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
  have h2 : (r:ℤ)^2*r^2-p^3 ≤ (r:ℤ)^2*r^2-1 := by
    have := pow_le_pow_left₀ (by decide : (0:ℤ)≤1) (show (1:ℤ)≤p by omega) 3
    norm_num at this
    omega
  have h3 : ((r:ℤ)-1)^2 ≤ (r:ℤ)^2 := by nlinarith
  have h4 : 0 ≤ (r:ℤ)^2*r^2-1 := by nlinarith [show (1:ℤ)≤(r:ℤ)^2 by nlinarith]
  have h5 := mul_le_mul h2 h3 (sq_nonneg _) h4
  zify [show p≤r by omega]
  push_cast at h1
  apply lt_of_mul_lt_mul_left _ h4
  linarith only [h1,mul_le_mul_of_nonneg_left h5
    (show (0:ℤ)≤v.primeFactorsList.length by positivity)]

lemma square_product (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    (p^2*q).totient+p*(p+q-1)=p^2*q ∧
    σ 1 (p^2*q)+(p^2*q).totient=2*(p^2*q)+q+2*p+1 := by
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  have hq' : σ 1 q=q+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hq
  rw [Nat.totient_mul hc,Nat.totient_prime hq, Nat.totient_prime_pow_succ hp 1,
    isMultiplicative_sigma.map_mul_of_coprime hc,hq',sigma_one_apply_prime_pow hp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
  zify [hp.pos,hq.pos,show 1 ≤ p+q by have := hp.pos;omega]
  constructor <;> ring

end LongPartner

/-
# The single square in the positive twelve-shift branch

The bound on the gap uses @para1lel's PR 355206. The finite residue
argument adapts the method for a different polynomial in PR 355576.
Here the determinant has an additional factor of two after peeling
the repeated prime from the lower endpoint.
-/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace JumpGap

theorem root {p k n : ℕ} (hp : p%4=3) (hn : n≤21) (hk : n≤k)
    (hd : 2^k ∣ p^4+11*p+6) : p % 2^n = 1091643 % 2^n := by
  let x : ℕ := 1091643
  let C := (p+x)*(p^2+x^2)+11
  have he : Odd C := by
    have h0 : 2 ∣ p+x := by unfold x;omega
    have h1 := dvd_mul_of_dvd_left h0 (p^2+x^2)
    unfold C
    exact Nat.odd_iff.mpr (by omega)
  have h1 : 2^n ∣ x^4+11*x+6 := (pow_dvd_pow 2 hn).trans
    (by unfold x; decide : 2^21 ∣ x^4+11*x+6)
  have h2 := (pow_dvd_pow 2 hk).trans hd
  have h3 : C*p+(x^4+11*x+6)=C*x+(p^4+11*p+6) := by unfold C;ring
  have h4 := congrArg (· % (2^n)) h3
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h1,Nat.add_zero,Nat.mod_mod,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd h2,Nat.add_zero,Nat.mod_mod] at h4
  exact Nat.ModEq.cancel_left_of_coprime (he.coprime_two_left.pow_left n)
    (show C*p ≡ C*x [MOD 2^n] from h4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem gap_check :
    ∀ i : Fin 40, 2 ≤ i.val →
      let d := 2*i.val
      let a := 2^(max 3 (d/4+1))
      let B := d^2+3*d+6
      B < 22*a ∧
        ∀ b : Fin 22, let t := 1091643%a+a*b.val
          7 ≤ t → d ≤ t → ¬ t+d ∣ B := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem small_check :
    ∀ n : Fin 21, 3 ≤ n.val →
      ∀ x : Fin 80, 7 ≤ x.val → x.val < 4*n.val →
        x.val % 2^n.val = 1091643 % 2^n.val → x.val=11 ∧ n.val≤4 := by
  decide +kernel

theorem exponential {n : ℕ} (hn : 72≤n) : 3*(22*n^2)^4 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 72*(k+1) ≤ 73*k := by omega
    have h2 := Nat.pow_le_pow_left h1 8
    rw [mul_pow 72,mul_pow 73] at h2
    rw [pow_succ 2 k]
    simp only [mul_pow, ← pow_mul] at ih ⊢
    norm_num at h2 ih ⊢
    omega

theorem split_bound {p d k : ℕ}
    (hs : p*(p+d)*d < k*((p+d)^2+(p+d)*p+p^2)) :
    p < 4*k ∨ d < 4*k := by
  by_contra! bad
  rcases le_total p d with h1|h1
  · have g := Nat.mul_le_mul_left ((p+d)^2+(p+d)*p+p^2) bad.1
    linarith only [hs,g,Nat.mul_le_mul_left p (Nat.pow_le_pow_left h1 2),Nat.zero_le (p^2*d)]
  · have g := Nat.mul_le_mul_left ((p+d)^2+(p+d)*p+p^2) bad.2
    nlinarith only [hs,g,Nat.mul_le_mul_left d (Nat.pow_le_pow_left h1 2),Nat.zero_le (p*d^2)]

theorem sieve {p d k : ℕ} (hp : 7 ≤ p) (hp4 : p%4=3) (hd : 4 ≤ d) (hde : 2 ∣ d)
    (hk : 3 ≤ k) (hdiv : 2^k ∣ p^4+11*p+6)
    (hs : p*(p+d)*d < k*((p+d)^2+(p+d)*p+p^2))
    (ht : p+d ∣ p^2-3*p+6) : False := by
  have ht' : p+d ∣ d^2+3*d+6 := by
    zify [show 3*p≤p^2 by nlinarith] at ht
    have h := dvd_sub ht (dvd_mul_right ((p:ℤ)+d) ((p:ℤ)-d-3))
    rw [show (p:ℤ)^2-3*p+6-(p+d)*(p-d-3)=(d:ℤ)^2+3*d+6 by ring] at h
    exact_mod_cast h
  have low := Nat.le_of_dvd (show 0<d^2+3*d+6 by omega) ht'
  have split := split_bound hs
  have lim : p ≤ 22*k^2 := by
    rcases split with h|h
    · nlinarith
    · nlinarith [Nat.pow_le_pow_left h.le 2]
  have k72 : k<72 := by
    by_contra! bad
    have a := exponential bad
    have b := Nat.pow_le_pow_left lim 4
    have c := Nat.le_of_dvd (show 0<p^4+11*p+6 by omega) hdiv
    have h : 11*p+6 ≤ 2*p^4 := by nlinarith [show p^2≤p^4 by exact Nat.pow_le_pow_right (by omega) (by decide)]
    omega
  have k21 : k<21 := by
    by_contra! bad
    have h := root hp4 (le_refl 21) bad hdiv
    have u := Nat.pow_le_pow_left k72.le 2
    norm_num at u
    rw [Nat.mod_eq_of_lt (show p<2^21 by omega)] at h
    omega
  by_cases small : p<4*k
  · obtain ⟨e,hk'⟩ := small_check ⟨k,k21⟩ hk ⟨p,by omega⟩ hp small (root hp4 k21.le le_rfl hdiv)
    change p=11 at e
    change k≤4 at hk'
    subst p
    have h : d < 20 := by
      by_contra! z
      nlinarith only [z,hs,Nat.mul_le_mul_right ((11+d)^2+(11+d)*11+11^2) hk',show 400≤d^2 by nlinarith]
    interval_cases d <;> norm_num at ht
  · have bound : d<4*k := split.resolve_left small
    obtain ⟨i,rfl⟩ := hde
    let d := 2*i
    let a := 2^(max 3 (d/4+1))
    have he : p%a = 1091643%a := root hp4 (by dsimp [d]; omega) (by dsimp [d]; omega) hdiv
    obtain ⟨hb,hn⟩ := gap_check ⟨i,by omega⟩ (by simp;omega)
    have hlt : p < 22*a := lt_of_le_of_lt (le_trans (Nat.le_add_right p (2*i)) low) hb
    have ha : 0<a := by unfold a; positivity
    have hb' := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have h := hn ⟨p/a,hb'⟩
    have hx : 1091643%a+a*(p/a)=p := (congrArg (·+a*(p/a)) he.symm).trans (Nat.mod_add_div p a)
    change 7 ≤ 1091643%a+a*(p/a) → d ≤ 1091643%a+a*(p/a) →
      ¬ 1091643%a+a*(p/a)+d ∣ d^2+3*d+6 at h
    rw [hx] at h
    exact h hp (by dsimp [d];omega) ht'

end JumpGap

open LongPartner

/-
# Exclusion of the whole p²q case for the twelve-shift target

The imported file P355206 is the A056777 reduction by @para1lel,
https://github.com/lefttosolve2/open-math-agents/pull/355206 .
Only its proved lemmas are used. No residual hypothesis is assumed.
-/
open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace JumpGap

/-- The extra multiplicity contributes two beyond the odd-exponent count. -/
theorem length_five {x : ℕ} (hx : 0<x) (bad : ¬Squarefree x)
    (cnt : 3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card) :
    5 ≤ x.primeFactorsList.length := by
  rw [Nat.squarefree_iff_factorization_le_one hx.ne'] at bad
  push Not at bad
  obtain ⟨p,hp⟩ := bad
  have hmem : p ∈ x.primeFactors := by
    have hz : x.factorization p ≠ 0 := by omega
    simp only [ne_eq, Nat.factorization_eq_zero_iff] at hz
    exact Nat.mem_primeFactors.mpr ⟨by tauto,by tauto,hx.ne'⟩
  have l : (∑ t ∈ x.primeFactors, ((if Odd (x.factorization t) then 1 else 0) +
      (if t=p then 2 else 0))) ≤ ∑ t ∈ x.primeFactors, x.factorization t := by
    apply Finset.sum_le_sum
    intro t ht
    simp only [Nat.odd_iff]
    split_ifs with o e e <;> first | subst t; omega | omega
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite_eq' _ p, if_pos hmem] at l
  have e := List.sum_toFinset_count_eq_length x.primeFactorsList
  simp only [Nat.toFinset_factors,Nat.primeFactorsList_count_eq] at e
  omega

/-- A factor (p−1) in one coefficient and (r−1) in φ(r²) gain one
power of two over the plain determinant for the squarefree part. -/
theorem extra_bit {p q m r v : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp4 : p%4=3) (odd : Odd m) (hr : r.Prime)
    (he : m=r^2*v) (hs : Squarefree v) (hc : r.Coprime v)
    (phi : (p^2*q).totient=m.totient+12)
    (sig : σ 1 (p^2*q)=σ 1 m+12) :
    2^v.primeFactorsList.length ∣ p^4+11*p+6 := by
  have hr2 := (dvd_pow_self r (by decide : (2:ℕ)≠0)).trans
    (show r^2 ∣ m by rw [he];exact dvd_mul_right _ _)
  have hr0 := Nat.odd_iff.mp (odd.of_dvd_nat hr2)
  have ov : Odd v := odd.of_dvd_nat (by rw [he];exact dvd_mul_left _ _)
  have H := sf_two hs ov
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hrp := hr.pos
  have cop := ((Nat.coprime_primes hp hq).mpr hne).pow_left 2
  rw [Nat.totient_mul cop,Nat.totient_prime_pow_succ hp 1,pow_one,
    Nat.totient_prime hq] at phi
  have sp : σ 1 (p^2)=p^2+p+1 := by
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
    ring
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,sp,
    show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq] at sig
  have u : 2*2^v.primeFactorsList.length ∣ m.totient := by
    rw [he,Nat.totient_mul (hc.pow_left 2),Nat.totient_prime_pow_succ hr 1]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (show 2∣r-1 by omega) _) H.1
  have w : 2^v.primeFactorsList.length ∣ σ 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left 2)]
    exact H.2.trans (dvd_mul_left _ _)
  have h1 := Nat.mul_dvd_mul (show 2 ∣ p*(p-1) from dvd_mul_of_dvd_right (by omega) _) w
  have h2 := dvd_mul_of_dvd_right u (p^2+p+1)
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
  convert Nat.dvd_sub h1 h2 using 1
  symm
  apply Nat.sub_eq_of_eq_add
  zify [hp0,hq0] at phi sig ⊢
  linear_combination ((p:ℤ)^2+p+1)*phi - ((p:ℤ)*(p-1))*sig

private theorem eliminate_two {m p q : ℕ} (hp : 7 ≤ p) (hq : p^3 ≤ q)
    (he : m+12=p^2*q) (ht : m.totient+p*(p+q-1)=m)
    (hu : σ 1 m+m.totient=2*m+q+2*p+1)
    (hr : (p+2).Prime) (hd : (p+2)^2 ∣ m) (hm : m≠0) : False := by
  have h := (square_moments hm hr hd).2
  zify [show 1≤p+q by omega] at ht hu he hq
  push_cast at h
  rw [show (σ 1 m:ℤ)+m.totient-2*m=q+2*(p:ℤ)+1 by linarith only [hu],
      show (m:ℤ)-m.totient=(p:ℤ)*(p+q-1) by linarith only [ht],
      show (m:ℤ)=(p:ℤ)^2*q-12 by linarith only [he]] at h
  obtain ⟨u,hu,eu⟩ : ∃ u : ℤ, 0 ≤ u ∧ (p:ℤ)=u+7 := ⟨p-7,by omega,by omega⟩
  obtain ⟨b,hb,eb⟩ : ∃ b : ℤ, 0 ≤ b ∧ (q:ℤ)=p^3+b := ⟨q-(p:ℤ)^3,by omega,by omega⟩
  have pos : 0 < b*u + 5*b + u^4 + 24*u^3 + 200*u^2 + 637*u + 512 := by positivity
  rw [eb,eu] at h
  linarith only [h,pos]

/-- This case is the whole remaining direction of the single-square
hypothesis of PR 355206 when p is 3 mod 4 and p ≥ 7. -/
theorem long_exclusion {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp7 : 7≤p) (hp4 : p%4=3) (odd : Odd m) (hl : 5 ≤ m.primeFactorsList.length)
    (he : m+12=p^2*q) (phi : (p^2*q).totient=m.totient+12)
    (sig : σ 1 (p^2*q)=σ 1 m+12) : False := by
  obtain ⟨ht,hu⟩ := square_product hp hq hne
  have h : p.Prime ∧ q.Prime ∧ p ≠ q ∧ 5 ≤ m.primeFactorsList.length ∧
      (p^2*q+12=m ∨ m+12=p^2*q) ∧ m.totient+p*(p+q-1)=m ∧
      σ 1 m+m.totient=2*m+q+2*p+1 :=
    ⟨hp,hq,hne,hl,Or.inr he,by omega,by omega⟩
  rcases (Pair.classify h).resolve_left (Pair.no_squarefree h) with
    ⟨r,v,hr,hr',e,hs,hc⟩ | ⟨r,v,hr,hr',e,hs,hc⟩ | ⟨r,s,v,hr,hs,hr',hs',hrs,e,hv,hc⟩
  · have rr : r^2 ∣ m := by rw [e];exact dvd_mul_right _ _
    have h2 : r≠p+2 := by
      intro eq
      subst r
      exact eliminate_two hp7 (Pair.large_q h) he h.2.2.2.2.2.1 h.2.2.2.2.2.2 hr rr odd.pos.ne'
    have hr0 := Nat.odd_iff.mp (odd.of_dvd_nat ((dvd_pow_self r (by decide : (2:ℕ)≠0)).trans rr))
    have hdiv := extra_bit hp hq hne hp4 odd hr e hs hc phi sig
    have hd := (Pair.small_gap h) ((dvd_pow_self r (by decide : (2:ℕ) ≠ 0)).trans rr)
        (square_totient hr rr) he
    have div := (hr.dvd_mul.mp hd).resolve_left
      (fun d => h2 (by have := Nat.le_of_dvd (by omega : 0<p+2) d;omega))
    have hv : 3 ≤ v.primeFactorsList.length := by
      rw [e,len_mul (pow_ne_zero _ hr.ne_zero) hs.ne_zero,hr.primeFactorsList_pow] at hl
      simp at hl; omega
    have hv' : 1 < v := by
      have := hs.ne_zero
      by_contra! t
      rw [show v=1 by omega] at hv
      simp at hv
    have slope := (Pair.one_slope h) hr hr' e hs hc hv'
    obtain ⟨d,hd,ed⟩ : ∃ d : ℕ, 4 ≤ d ∧ r=p+d := ⟨r-p,by omega,by omega⟩
    rw [ed,Nat.add_sub_cancel_left] at slope
    rw [ed] at div
    exact sieve hp7 hp4 hd (by omega) hv hdiv slope div
  · have hd : r^2 ∣ m := by rw [e,pow_succ r 2, mul_assoc]; exact dvd_mul_right _ _
    have ht : r^2 ∣ m.totient := by
      rw [e,Nat.totient_mul (hc.pow_left 3), Nat.totient_prime_pow_succ hr 2,mul_assoc]
      exact dvd_mul_right _ _
    have := Pair.cube_sign h hr hr' hd ht
    omega
  · have hh : 1<v := by
      have := hv.ne_zero
      by_contra! hh
      rw [show v=1 by omega,mul_one] at e
      rw [e,len_mul (pow_ne_zero _ hr.ne_zero) (pow_ne_zero _ hs.ne_zero),
        hr.primeFactorsList_pow,hs.primeFactorsList_pow] at hl
      simp at hl
    have hc' : (r^2*s^2).Coprime v := by rw [← mul_pow]; exact hc.pow_left 2
    have e' : m=(r*s)^2*v := by rw [e,mul_pow]
    have hm : r*s ∣ m := by rw [e',pow_two,mul_assoc];exact dvd_mul_right _ _
    have ht : m.totient=r*s*((r-1)*(s-1))*v.totient := by
      rw [e,Nat.totient_mul hc',
        Nat.totient_mul ((((Nat.coprime_primes hr hs).mpr hrs).pow_left 2).pow_right 2),
        Nat.totient_prime_pow_succ hr 1,Nat.totient_prime_pow_succ hs 1]
      ring
    have ht' : r*s ∣ m.totient := by rw [ht,mul_assoc];exact dvd_mul_right _ _
    have hx := (Pair.two_balance h) hr' hs' hh e' ht
    have := (Pair.two_sign h) hr hs hrs hr' hs' hx hm ht'
    omega

/-- Complete exclusion of the exponent pair (2,1) on H4. -/
theorem full_cubic {x r s : ℕ} (odd : Odd x) (hA : OeisA56777.A x)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (lr : r%4 = 3) (ls : s%8 = 3)
    (eq : x+12 = r^2*s)
    (cnt : 3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card) : False := by
  obtain ⟨phi,sig⟩ := hA.2.2
  rw [eq] at phi sig
  have rr := Frontiers.remaining (j:=1) (d:=1) hr hs hrs lr ls (by decide) (by decide) cnt odd
    (by simpa using phi) (.inr ⟨by simpa using eq,by simpa using sig⟩)
  have bad := rr.1.resolve_right (by simp)
  exact long_exclusion hr hs hrs (rr.2.2 rfl rfl).1 lr odd (length_five odd.pos bad cnt) eq phi sig

end JumpGap

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ x r s j : ℕ, Odd x → OeisA56777.A x →
    r.Prime → s.Prime → r ≠ s → r%4=3 → s%8=3 → 2≤j →
    x+12=r^(2*j)*s → 3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card →
    x / (∏ p ∈ x.primeFactors, p) ∣ 12*(r+s-1) →
    (Squarefree x → 4 ≤ x.primeFactors.card) → False

def H2 : Prop :=
  ∀ x r s j d : ℕ, Odd x → OeisA56777.A x →
    r.Prime → s.Prime → r ≠ s → r%4=3 → s%8=3 → 1≤j → 5≤d → d%4=1 →
    x+12=r^(2*j)*s^d → 3 ≤ (x.primeFactors.filter fun p => Odd (x.factorization p)).card →
    x / (∏ p ∈ x.primeFactors, p) ∣ 12*(r+s-1) →
    (r^(2*j-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ) ∨
     s^(d-1) < (∑ w ∈ (x).primeFactors, w^((x).factorization w - 1) : ℕ)) →
    (Squarefree x → 4 ≤ x.primeFactors.card) → False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1.H4 := by
  intro simple both x r s j d ox hx hr hs hne lr ls hj hd eq cnt
  obtain ⟨ht,hu⟩ := hx.2.2
  have dv := MixedJump.full_dvd hr hs hne hj hd eq ht
  have ht' := ht
  have hu' := hu
  rw [eq] at ht' hu'
  have cond := Frontiers.remaining hr hs hne lr ls hj hd cnt ox ht'
    (Or.inr ⟨eq,hu'⟩)
  have card : Squarefree x → 4 ≤ x.primeFactors.card := fun sq =>
    (cond.1.resolve_left (not_not.mpr sq)).1
  by_cases hd1 : d = 1
  · subst d
    rw [pow_one] at eq
    by_cases hj1 : j = 1
    · subst j
      rw [mul_one] at eq
      exact JumpGap.full_cubic ox hx hr hs hne lr ls eq cnt
    exact simple x r s j ox hx hr hs hne lr ls (by omega) eq cnt dv card
  exact both x r s j d ox hx hr hs hne lr ls hj (by omega) hd eq cnt dv
    (cond.2.1.resolve_left hd1) card

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R2
