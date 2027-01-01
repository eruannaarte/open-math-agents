import GapFactors
namespace NegativeSmall
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem squared_gap_18 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬9636797^2∣(9636797+18)^6*((m-1)*9636797+1-18)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_20 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬725537^2∣(725537+20)^6*((m-1)*725537+1-20)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_22 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬198414833^2∣(198414833+22)^6*((m-1)*198414833+1-22)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_24 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬10465163^2∣(10465163+24)^6*((m-1)*10465163+1-24)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_26 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬52181719^2∣(52181719+26)^6*((m-1)*52181719+1-26)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_28 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬581369^2∣(581369+28)^6*((m-1)*581369+1-28)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_32 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬5133559^2∣(5133559+32)^6*((m-1)*5133559+1-32)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_36 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬86971897^2∣(86971897+36)^6*((m-1)*86971897+1-36)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_40 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬700631579^2∣(700631579+40)^6*((m-1)*700631579+1-40)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_42 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬18754191793^2∣(18754191793+42)^6*((m-1)*18754191793+1-42)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_44 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬1082581^2∣(1082581+44)^6*((m-1)*1082581+1-44)-12 := by
 interval_cases m <;> norm_num
theorem squared_gap_48 (m : ℕ) (lower : 2 ≤ m) (bound : m ≤ 49) :
 ¬9580629197^2∣(9580629197+48)^6*((m-1)*9580629197+1-48)-12 := by
 interval_cases m <;> norm_num
theorem finite_no_number {A t m : ℕ}
 (ht : t.Prime) (large : 500000 < t) (gap : 2 ≤ A) (even : Even A)
 (small : A < m) (bound : m ≤ 49)
 (first : t∣A^6*(A-1)+12)
 (second : t^2∣(t+A)^6*((m-1)*t+1-A)-12) : False := by
 have a48 : A ≤ 48 := by omega
 have lower : 2 ≤ m := by omega
 have ev : A%2=0 := Nat.even_iff.mp even
 interval_cases A
 · exact gap_2 t ht large first
 · omega
 · exact gap_4 t ht large first
 · omega
 · exact gap_6 t ht large first
 · omega
 · exact gap_8 t ht large first
 · omega
 · exact gap_10 t ht large first
 · omega
 · exact gap_12 t ht large first
 · omega
 · exact gap_14 t ht large first
 · omega
 · exact gap_16 t ht large first
 · omega
 · have eq := gap_18 t ht large first
   subst t
   exact squared_gap_18 m lower bound second
 · omega
 · have eq := gap_20 t ht large first
   subst t
   exact squared_gap_20 m lower bound second
 · omega
 · have eq := gap_22 t ht large first
   subst t
   exact squared_gap_22 m lower bound second
 · omega
 · have eq := gap_24 t ht large first
   subst t
   exact squared_gap_24 m lower bound second
 · omega
 · have eq := gap_26 t ht large first
   subst t
   exact squared_gap_26 m lower bound second
 · omega
 · have eq := gap_28 t ht large first
   subst t
   exact squared_gap_28 m lower bound second
 · omega
 · exact gap_30 t ht large first
 · omega
 · have eq := gap_32 t ht large first
   subst t
   exact squared_gap_32 m lower bound second
 · omega
 · exact gap_34 t ht large first
 · omega
 · have eq := gap_36 t ht large first
   subst t
   exact squared_gap_36 m lower bound second
 · omega
 · exact gap_38 t ht large first
 · omega
 · have eq := gap_40 t ht large first
   subst t
   exact squared_gap_40 m lower bound second
 · omega
 · have eq := gap_42 t ht large first
   subst t
   exact squared_gap_42 m lower bound second
 · omega
 · have eq := gap_44 t ht large first
   subst t
   exact squared_gap_44 m lower bound second
 · omega
 · exact gap_46 t ht large first
 · omega
 · have eq := gap_48 t ht large first
   subst t
   exact squared_gap_48 m lower bound second
end NegativeSmall
#print axioms NegativeSmall.squared_gap_18
#print axioms NegativeSmall.squared_gap_20
#print axioms NegativeSmall.squared_gap_22
#print axioms NegativeSmall.squared_gap_24
#print axioms NegativeSmall.squared_gap_26
#print axioms NegativeSmall.squared_gap_28
#print axioms NegativeSmall.squared_gap_32
#print axioms NegativeSmall.squared_gap_36
#print axioms NegativeSmall.squared_gap_40
#print axioms NegativeSmall.squared_gap_42
#print axioms NegativeSmall.squared_gap_44
#print axioms NegativeSmall.squared_gap_48
#print axioms NegativeSmall.finite_no_number
