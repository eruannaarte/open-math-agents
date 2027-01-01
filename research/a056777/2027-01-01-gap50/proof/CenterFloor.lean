import Mathlib
namespace CenterFloor

theorem interval_positive {n t : ℝ} (hn : 4 ≤ n)
    (lower : (n-1)^2 ≤ t) (upper : t ≤ n^2-2) :
    0 < (n*t-(n-1))^2-t^3 := by
  let a := t-(n-1)^2
  let b := n^2-2-t
  let d := 2*n-3
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hab : a+b=d := by dsimp [a,b,d]; ring
  let C0 := n*(n-2)*(n-1)^2*(2*n-3)
  let C1 := (n-1)*(2*n-3)*(2*n^3-2*n^2-5*n+3)
  let C2 := (2*n-3)*(n^4-3*n^2-2*n+3)
  let C3 := (2*n-3)*(n^2-3)
  have nv : 0 ≤ n-4 := by linarith
  have np : 0 < n := by linarith
  have n1p : 0 < n-1 := by linarith
  have n2p : 0 < n-2 := by linarith
  have dp : 0 < 2*n-3 := by linarith
  have hc0 : 0 < C0 := by dsimp [C0]; positivity
  have hc1 : 0 < C1 := by
    have e : 2*n^3-2*n^2-5*n+3 =
        2*(n-4)^3+22*(n-4)^2+75*(n-4)+79 := by ring
    dsimp [C1]; rw [e]; positivity
  have hc2 : 0 < C2 := by
    have e : n^4-3*n^2-2*n+3 =
        (n-4)^4+16*(n-4)^3+93*(n-4)^2+230*(n-4)+203 := by ring
    dsimp [C2]; rw [e]; positivity
  have hc3 : 0 < C3 := by
    have e : n^2-3=(n-4)^2+8*(n-4)+13 := by ring
    dsimp [C3]; rw [e]; positivity
  have cert : d^3*((n*t-(n-1))^2-t^3)=
      C0*b^3+C1*a*b^2+C2*a^2*b+C3*a^3 := by
    dsimp [a,b,d,C0,C1,C2,C3]; ring
  have positive : 0 < C0*b^3+C1*a*b^2+C2*a^2*b+C3*a^3 := by
    have h1 : 0 ≤ C1*a*b^2 := by positivity
    have h2 : 0 ≤ C2*a^2*b := by positivity
    rcases lt_or_eq_of_le ha with hap|haz
    · have h3 : 0 < C3*a^3 := by positivity
      have h0 : 0 ≤ C0*b^3 := by positivity
      linarith
    · have hbp : 0 < b := by linarith
      have h0 : 0 < C0*b^3 := by positivity
      have h3 : 0 ≤ C3*a^3 := by positivity
      linarith
  have mulpos : 0 < d^3*((n*t-(n-1))^2-t^3) := by rwa [cert]
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < d^3)).mp mulpos

theorem sharp_floor {n k t q : ℕ} (hn : 4 ≤ n) (kt : k < t)
    (kn : k ≤ n-1) (tpos : 0 < t) (qvalue : q+k=n*t)
    (sharp : q^2<t^3) : n^2-1 ≤ t := by
  have qlower : (n-1)*t < q := by
    have e : n*t=(n-1)*t+t := by
      calc n*t = (n-1+1)*t := by congr 1; omega
           _ = (n-1)*t+t := by ring
    omega
  have tlower : (n-1)^2 < t := by
    by_contra! bad
    have squares : ((n-1)*t)^2 < q^2 := Nat.pow_lt_pow_left qlower (by decide)
    have prod : t^3 ≤ (n-1)^2*t^2 := by nlinarith only [Nat.mul_le_mul_right (t^2) bad]
    nlinarith only [squares,prod,sharp]
  by_contra! bad
  have tupper : t ≤ n^2-2 := by omega
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have lower : ((n:ℝ)-1)^2 ≤ t := by
    have nn : 1 ≤ n := by omega
    exact_mod_cast (Nat.le_of_lt tlower)
  have upper : (t:ℝ) ≤ (n:ℝ)^2-2 := by
    have n2 : 2 ≤ n^2 := by nlinarith
    exact_mod_cast tupper
  have pos := interval_positive hnr lower upper
  have value : (q:ℝ)+(k:ℝ)=(n:ℝ)*t := by exact_mod_cast qvalue
  have kr : (k:ℝ) ≤ (n:ℝ)-1 := by
    have nn : 1 ≤ n := by omega
    exact_mod_cast kn
  have base : 0 ≤ (n:ℝ)*t-((n:ℝ)-1) := by
    have nt : (1:ℝ) ≤ t := by exact_mod_cast tpos
    nlinarith
  have sq : ((n:ℝ)*t-((n:ℝ)-1))^2 ≤ (q:ℝ)^2 := by nlinarith
  have sr : (q:ℝ)^2 < (t:ℝ)^3 := by exact_mod_cast sharp
  linarith
/-- The centered lower bound follows from the natural transfer and sharp separation. -/
theorem actual_negative_profile {m A t p q : ℕ}
    (hm : 3 ≤ m) (odd : Odd m) (gap : 2 ≤ A) (small : A < m)
    (At : A < t) (pvalue : p=t+A) (transfer : p+q=m*t+1)
    (sharp : q^2<t^3) : m^2 ≤ t+2*m := by
  by_cases three : m=3
  · subst m
    have av : A=2 := by omega
    nlinarith
  have m5 : 5 ≤ m := by have := Nat.odd_iff.mp odd; omega
  have mt : m*t=(m-1)*t+t := by
    calc m*t = (m-1+1)*t := by congr 1; omega
         _ = (m-1)*t+t := by ring
  have qvalue : q+(A-1)=(m-1)*t := by omega
  have bound := sharp_floor (by omega : 4 ≤ m-1)
      (by omega : A-1<t) (by omega : A-1 ≤ (m-1)-1)
      (by omega : 0<t) qvalue sharp
  have mb : m-1+1=m := by omega
  have nsq : 1 ≤ (m-1)^2 := by nlinarith
  have hsub : (m-1)^2-1+1=(m-1)^2 := by omega
  nlinarith

end CenterFloor
#print axioms CenterFloor.interval_positive
#print axioms CenterFloor.sharp_floor

#print axioms CenterFloor.actual_negative_profile
