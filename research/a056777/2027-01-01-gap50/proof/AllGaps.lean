import GapResidue
import NumberProfile
import CenterFloor
namespace NegativeGapAllM
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private theorem row_18 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 9636797+2*m)
    (number : (9636797:ℤ)^2  ∣  (9636797+18)^6*(((m:ℤ)-1)*9636797+1-18)-12) : False := by
  have mb : m ≤ 3105 := by nlinarith
  exact linear_rejection (t:=9636797) (A:=18) (m:=(m:ℤ)) (rho:=6424453)
      (upper:=3105) (inv:=803065) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_20 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 725537+2*m)
    (number : (725537:ℤ)^2  ∣  (725537+20)^6*(((m:ℤ)-1)*725537+1-20)-12) : False := by
  have mb : m ≤ 852 := by nlinarith
  exact linear_rejection (t:=725537) (A:=20) (m:=(m:ℤ)) (rho:=166645)
      (upper:=852) (inv:=665074) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_22 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 198414833+2*m)
    (number : (198414833:ℤ)^2  ∣  (198414833+22)^6*(((m:ℤ)-1)*198414833+1-22)-12) : False := by
  have mb : m ≤ 14086 := by nlinarith
  exact linear_rejection (t:=198414833) (A:=22) (m:=(m:ℤ)) (rho:=54113122)
      (upper:=14086) (inv:=148811123) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_24 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 10465163+2*m)
    (number : (10465163:ℤ)^2  ∣  (10465163+24)^6*(((m:ℤ)-1)*10465163+1-24)-12) : False := by
  have mb : m ≤ 3235 := by nlinarith
  exact linear_rejection (t:=10465163) (A:=24) (m:=(m:ℤ)) (rho:=7848074)
      (upper:=3235) (inv:=872095) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_26 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 52181719+2*m)
    (number : (52181719:ℤ)^2  ∣  (52181719+26)^6*(((m:ℤ)-1)*52181719+1-26)-12) : False := by
  have mb : m ≤ 7224 := by nlinarith
  exact linear_rejection (t:=52181719) (A:=26) (m:=(m:ℤ)) (rho:=9365648)
      (upper:=7224) (inv:=30439334) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_28 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 581369+2*m)
    (number : (581369:ℤ)^2  ∣  (581369+28)^6*(((m:ℤ)-1)*581369+1-28)-12) : False := by
  have mb : m ≤ 763 := by nlinarith
  exact linear_rejection (t:=581369) (A:=28) (m:=(m:ℤ)) (rho:=323389)
      (upper:=763) (inv:=145340) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_32 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 5133559+2*m)
    (number : (5133559:ℤ)^2  ∣  (5133559+32)^6*(((m:ℤ)-1)*5133559+1-32)-12) : False := by
  have mb : m ≤ 2266 := by nlinarith
  exact linear_rejection (t:=5133559) (A:=32) (m:=(m:ℤ)) (rho:=3298680)
      (upper:=2266) (inv:=427794) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_36 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 86971897+2*m)
    (number : (86971897:ℤ)^2  ∣  (86971897+36)^6*(((m:ℤ)-1)*86971897+1-36)-12) : False := by
  have mb : m ≤ 9326 := by nlinarith
  exact linear_rejection (t:=86971897) (A:=36) (m:=(m:ℤ)) (rho:=14492768)
      (upper:=9326) (inv:=79724236) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_40 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 700631579+2*m)
    (number : (700631579:ℤ)^2  ∣  (700631579+40)^6*(((m:ℤ)-1)*700631579+1-40)-12) : False := by
  have mb : m ≤ 26470 := by nlinarith
  exact linear_rejection (t:=700631579) (A:=40) (m:=(m:ℤ)) (rho:=595536108)
      (upper:=26470) (inv:=525473681) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_42 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 18754191793+2*m)
    (number : (18754191793:ℤ)^2  ∣  (18754191793+42)^6*(((m:ℤ)-1)*18754191793+1-42)-12) : False := by
  have mb : m ≤ 136946 := by nlinarith
  exact linear_rejection (t:=18754191793) (A:=42) (m:=(m:ℤ)) (rho:=2679170222)
      (upper:=136946) (inv:=7814246577) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_44 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 1082581+2*m)
    (number : (1082581:ℤ)^2  ∣  (1082581+44)^6*(((m:ℤ)-1)*1082581+1-44)-12) : False := by
  have mb : m ≤ 1041 := by nlinarith
  exact linear_rejection (t:=1082581) (A:=44) (m:=(m:ℤ)) (rho:=656701)
      (upper:=1041) (inv:=631502) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

private theorem row_48 (m : ℕ) (hm : 1 ≤ m)
    (hfloor : m^2 ≤ 9580629197+2*m)
    (number : (9580629197:ℤ)^2  ∣  (9580629197+48)^6*(((m:ℤ)-1)*9580629197+1-48)-12) : False := by
  have mb : m ≤ 97881 := by nlinarith
  exact linear_rejection (t:=9580629197) (A:=48) (m:=(m:ℤ)) (rho:=5987893020)
      (upper:=97881) (inv:=5588700361) (by norm_num) (by exact_mod_cast hm)
      (by exact_mod_cast mb) (by norm_num) (by norm_num) number (by norm_num) (by norm_num)

theorem finite_gap_exclusion {A t m : ℕ}
    (ht : t.Prime) (large : 500000 < t) (gap : 2 ≤ A) (even : Even A)
    (cap : A ≤ 48) (hm : 1 ≤ m) (hfloor : m^2 ≤ t+2*m)
    (first : t ∣ A^6*(A-1)+12)
    (number : (t:ℤ)^2  ∣  ((t:ℤ)+A)^6*(((m:ℤ)-1)*t+1-A)-12) : False := by
  have ev : A%2=0 := Nat.even_iff.mp even
  interval_cases A
  · exact NegativeSmall.gap_2 t ht large first
  · omega
  · exact NegativeSmall.gap_4 t ht large first
  · omega
  · exact NegativeSmall.gap_6 t ht large first
  · omega
  · exact NegativeSmall.gap_8 t ht large first
  · omega
  · exact NegativeSmall.gap_10 t ht large first
  · omega
  · exact NegativeSmall.gap_12 t ht large first
  · omega
  · exact NegativeSmall.gap_14 t ht large first
  · omega
  · exact NegativeSmall.gap_16 t ht large first
  · omega
  · have eq := NegativeSmall.gap_18 t ht large first
    subst t
    exact row_18 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_20 t ht large first
    subst t
    exact row_20 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_22 t ht large first
    subst t
    exact row_22 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_24 t ht large first
    subst t
    exact row_24 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_26 t ht large first
    subst t
    exact row_26 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_28 t ht large first
    subst t
    exact row_28 m hm hfloor number
  · omega
  · exact NegativeSmall.gap_30 t ht large first
  · omega
  · have eq := NegativeSmall.gap_32 t ht large first
    subst t
    exact row_32 m hm hfloor number
  · omega
  · exact NegativeSmall.gap_34 t ht large first
  · omega
  · have eq := NegativeSmall.gap_36 t ht large first
    subst t
    exact row_36 m hm hfloor number
  · omega
  · exact NegativeSmall.gap_38 t ht large first
  · omega
  · have eq := NegativeSmall.gap_40 t ht large first
    subst t
    exact row_40 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_42 t ht large first
    subst t
    exact row_42 m hm hfloor number
  · omega
  · have eq := NegativeSmall.gap_44 t ht large first
    subst t
    exact row_44 m hm hfloor number
  · omega
  · exact NegativeSmall.gap_46 t ht large first
  · omega
  · have eq := NegativeSmall.gap_48 t ht large first
    subst t
    exact row_48 m hm hfloor number

theorem actual_number_profile {p q t A m V : ℕ}
    (ht : t.Prime) (large : 500000 < t) (gap : 2 ≤ A) (even : Even A)
    (small : A < m) (At : A < t) (odd : Odd m) (pvalue : p=t+A)
    (transfer : p+q=m*t+1) (sharp : q^2 < t^3)
    (number : t^2*V+12=p^6*q) : 50 ≤ A := by
  by_contra! bad
  have cap : A ≤ 48 := by have := Nat.even_iff.mp even; omega
  have hm : 3 ≤ m := by omega
  have hfloor := CenterFloor.actual_negative_profile hm odd gap small At pvalue transfer sharp
  have first := NegativeSmall.first_divisibility (by omega : 1 ≤ A) pvalue transfer number
  have pn : (p:ℤ)=(t:ℤ)+A := by exact_mod_cast pvalue
  have tr : (p:ℤ)+q=(m:ℤ)*t+1 := by exact_mod_cast transfer
  have qn : (q:ℤ)=((m:ℤ)-1)*t+1-A := by rw [pn] at tr; linarith
  have num : (t:ℤ)^2*V+12=(p:ℤ)^6*q := by exact_mod_cast number
  have nd : (t:ℤ)^2  ∣  ((t:ℤ)+A)^6*(((m:ℤ)-1)*t+1-A)-12 := by
    refine ⟨(V:ℤ), ?_⟩
    rw [←pn,←qn]
    linarith
  exact finite_gap_exclusion ht large gap even cap (by omega) hfloor first nd
end NegativeGapAllM
#print axioms NegativeGapAllM.finite_gap_exclusion
#print axioms NegativeGapAllM.actual_number_profile
