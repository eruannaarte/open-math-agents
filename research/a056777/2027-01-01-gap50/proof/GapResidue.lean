import Mathlib

namespace NegativeGapAllM

theorem linear_rejection {t A m rho upper inv : ℤ}
    (tpos : 0<t) (hm : 1 ≤ m) (mb : m≤upper) (ur : upper<rho) (rt : rho<t)
    (number : t^2 ∣ (t+A)^6*((m-1)*t+1-A)-12)
    (at_rho : t^2 ∣ (t+A)^6*((rho-1)*t+1-A)-12)
    (inverse : t ∣ inv*A^6-1) : False := by
  have raw : t^2 ∣ (t+A)^6*(m-rho)*t := by
    have e : ((t+A)^6*((m-1)*t+1-A)-12)-
        ((t+A)^6*((rho-1)*t+1-A)-12)=(t+A)^6*(m-rho)*t := by ring
    rw [←e]
    exact dvd_sub number at_rho
  have d0 : t ∣ (t+A)^6*(m-rho) := by
    apply Int.dvd_of_mul_dvd_mul_left (by omega : t≠0)
    simpa only [pow_two, mul_comm] using raw
  have poly : t ∣ (t+A)^6-A^6 := by
    have e : (t+A)^6-A^6=t*(t^5+6*t^4*A+15*t^3*A^2+
        20*t^2*A^3+15*t*A^4+6*A^5) := by ring
    rw [e]
    exact dvd_mul_right _ _
  have d1 : t ∣ A^6*(m-rho) := by
    have pd := dvd_mul_of_dvd_left poly (m-rho)
    have e : (t+A)^6*(m-rho)-((t+A)^6-A^6)*(m-rho)=A^6*(m-rho) := by ring
    rw [←e]
    exact dvd_sub d0 pd
  have d2 : t ∣ m-rho := by
    have e : inv*(A^6*(m-rho))-(inv*A^6-1)*(m-rho)=m-rho := by ring
    rw [←e]
    exact dvd_sub (dvd_mul_of_dvd_right d1 inv) (dvd_mul_of_dvd_left inverse (m-rho))
  have small : |m-rho|<t := by
    rw [abs_of_neg (by omega : m-rho<0)]
    omega
  have := Int.eq_zero_of_abs_lt_dvd d2 small
  omega

end NegativeGapAllM
#print axioms NegativeGapAllM.linear_rejection
