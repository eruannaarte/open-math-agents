import FiniteNumber
namespace NegativeSmall
open Nat

theorem first_divisibility {p q t A m V : ℕ}
 (Apos : 1 ≤ A) (pvalue : p=t+A) (transfer : p+q=m*t+1)
 (number : t^2*V+12=p^6*q) : t∣A^6*(A-1)+12 := by
 have eq := congrArg (fun x:ℕ => (x:ZMod t)) number
 have tr := congrArg (fun x:ℕ => (x:ZMod t)) transfer
 push_cast at eq tr
 have tz : (t:ZMod t)=0 := by simp
 rw [tz] at eq tr
 simp only [zero_pow (by decide:2≠0),zero_mul,zero_add,mul_zero,zero_add] at eq tr
 have pc : (p:ZMod t)=(A:ZMod t) := by simp [pvalue]
 rw [pc] at eq tr
 apply (ZMod.natCast_eq_zero_iff _ _).mp
 push_cast [Apos]
 linear_combination (A:ZMod t)^6*tr+eq

theorem actual_number_profile {p q t A m V : ℕ}
 (ht : t.Prime) (large : 500000 < t) (gap : 2 ≤ A) (even : Even A)
 (small : A < m) (bound : m ≤ 49) (pvalue : p=t+A)
 (transfer : p+q=m*t+1) (number : t^2*V+12=p^6*q) : False := by
 have first := first_divisibility (by omega:1 ≤ A) pvalue transfer number
 have qvalue : q=(m-1)*t+1-A := by
  have mp : 1 ≤ m := by omega
  have mt : m*t=(m-1)*t+t := by
   calc m*t = (m-1+1)*t := by congr 1; omega
        _ = (m-1)*t+t := by ring
  omega
 have second : t^2∣(t+A)^6*((m-1)*t+1-A)-12 := by
  rw [←pvalue,←qvalue,←number,Nat.add_sub_cancel]
  exact dvd_mul_right _ _
 exact finite_no_number ht large gap even small bound first second
end NegativeSmall
#print axioms NegativeSmall.first_divisibility
#print axioms NegativeSmall.actual_number_profile
