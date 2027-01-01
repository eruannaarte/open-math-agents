import SmallPrimes
namespace NegativeSmall
theorem gap_2 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣2^6*(2-1)+12) : False := by
  have decomposition : 2^6*(2-1)+12=2*2*19 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
      omega
    ·
      have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
      omega
  ·
    have eq : t=19 := (Nat.prime_dvd_prime_iff_eq ht prime_19).mp last
    omega
theorem gap_4 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣4^6*(4-1)+12) : False := by
  have decomposition : 4^6*(4-1)+12=2*2*3*5*5*41 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
          omega
      ·
        have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
        omega
    ·
      have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
      omega
  ·
    have eq : t=41 := (Nat.prime_dvd_prime_iff_eq ht prime_41).mp last
    omega
theorem gap_6 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣6^6*(6-1)+12) : False := by
  have decomposition : 6^6*(6-1)+12=2*2*3*19441 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
        omega
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
        omega
    ·
      have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
      omega
  ·
    have eq : t=19441 := (Nat.prime_dvd_prime_iff_eq ht prime_19441).mp last
    omega
theorem gap_8 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣8^6*(8-1)+12) : False := by
  have decomposition : 8^6*(8-1)+12=2*2*5*11*19*439 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
          omega
      ·
        have eq : t=11 := (Nat.prime_dvd_prime_iff_eq ht prime_11).mp r
        omega
    ·
      have eq : t=19 := (Nat.prime_dvd_prime_iff_eq ht prime_19).mp r
      omega
  ·
    have eq : t=439 := (Nat.prime_dvd_prime_iff_eq ht prime_439).mp last
    omega
theorem gap_10 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣10^6*(10-1)+12) : False := by
  have decomposition : 10^6*(10-1)+12=2*2*3*7*307*349 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
          omega
      ·
        have eq : t=7 := (Nat.prime_dvd_prime_iff_eq ht prime_7).mp r
        omega
    ·
      have eq : t=307 := (Nat.prime_dvd_prime_iff_eq ht prime_307).mp r
      omega
  ·
    have eq : t=349 := (Nat.prime_dvd_prime_iff_eq ht prime_349).mp last
    omega
theorem gap_12 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣12^6*(12-1)+12) : False := by
  have decomposition : 12^6*(12-1)+12=2*2*3*17*161009 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
          omega
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
          omega
      ·
        have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
        omega
    ·
      have eq : t=17 := (Nat.prime_dvd_prime_iff_eq ht prime_17).mp r
      omega
  ·
    have eq : t=161009 := (Nat.prime_dvd_prime_iff_eq ht prime_161009).mp last
    omega
theorem gap_14 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣14^6*(14-1)+12) : False := by
  have decomposition : 14^6*(14-1)+12=2*2*5*89*127*433 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
          omega
      ·
        have eq : t=89 := (Nat.prime_dvd_prime_iff_eq ht prime_89).mp r
        omega
    ·
      have eq : t=127 := (Nat.prime_dvd_prime_iff_eq ht prime_127).mp r
      omega
  ·
    have eq : t=433 := (Nat.prime_dvd_prime_iff_eq ht prime_433).mp last
    omega
theorem gap_16 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣16^6*(16-1)+12) : False := by
  have decomposition : 16^6*(16-1)+12=2*2*3*3*3*3*103*7541 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            rcases ht.dvd_mul.mp l with l|r
            ·
              rcases ht.dvd_mul.mp l with l|r
              ·
                have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
                omega
              ·
                have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
                omega
            ·
              have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
              omega
          ·
            have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
            omega
        ·
          have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
          omega
      ·
        have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
        omega
    ·
      have eq : t=103 := (Nat.prime_dvd_prime_iff_eq ht prime_103).mp r
      omega
  ·
    have eq : t=7541 := (Nat.prime_dvd_prime_iff_eq ht prime_7541).mp last
    omega
theorem gap_18 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣18^6*(18-1)+12) : t=9636797 := by
  have decomposition : 18^6*(18-1)+12=2*2*3*5*9636797 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
          omega
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
          omega
      ·
        have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
        omega
    ·
      have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
      omega
  ·
    have eq : t=9636797 := (Nat.prime_dvd_prime_iff_eq ht prime_9636797).mp last
    exact eq
theorem gap_20 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣20^6*(20-1)+12) : t=725537 := by
  have decomposition : 20^6*(20-1)+12=2*2*419*725537 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
        omega
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
        omega
    ·
      have eq : t=419 := (Nat.prime_dvd_prime_iff_eq ht prime_419).mp r
      omega
  ·
    have eq : t=725537 := (Nat.prime_dvd_prime_iff_eq ht prime_725537).mp last
    exact eq
theorem gap_22 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣22^6*(22-1)+12) : t=198414833 := by
  have decomposition : 22^6*(22-1)+12=2*2*3*198414833 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
        omega
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
        omega
    ·
      have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
      omega
  ·
    have eq : t=198414833 := (Nat.prime_dvd_prime_iff_eq ht prime_198414833).mp last
    exact eq
theorem gap_24 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣24^6*(24-1)+12) : t=10465163 := by
  have decomposition : 24^6*(24-1)+12=2*2*3*5*7*10465163 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
          omega
      ·
        have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
        omega
    ·
      have eq : t=7 := (Nat.prime_dvd_prime_iff_eq ht prime_7).mp r
      omega
  ·
    have eq : t=10465163 := (Nat.prime_dvd_prime_iff_eq ht prime_10465163).mp last
    exact eq
theorem gap_26 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣26^6*(26-1)+12) : t=52181719 := by
  have decomposition : 26^6*(26-1)+12=2*2*37*52181719 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
        omega
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
        omega
    ·
      have eq : t=37 := (Nat.prime_dvd_prime_iff_eq ht prime_37).mp r
      omega
  ·
    have eq : t=52181719 := (Nat.prime_dvd_prime_iff_eq ht prime_52181719).mp last
    exact eq
theorem gap_28 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣28^6*(28-1)+12) : t=581369 := by
  have decomposition : 28^6*(28-1)+12=2*2*3*5*373*581369 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
          omega
      ·
        have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
        omega
    ·
      have eq : t=373 := (Nat.prime_dvd_prime_iff_eq ht prime_373).mp r
      omega
  ·
    have eq : t=581369 := (Nat.prime_dvd_prime_iff_eq ht prime_581369).mp last
    exact eq
theorem gap_30 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣30^6*(30-1)+12) : False := by
  have decomposition : 30^6*(30-1)+12=2*2*3*11*17*311*30293 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            rcases ht.dvd_mul.mp l with l|r
            ·
              have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
              omega
            ·
              have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
              omega
          ·
            have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
            omega
        ·
          have eq : t=11 := (Nat.prime_dvd_prime_iff_eq ht prime_11).mp r
          omega
      ·
        have eq : t=17 := (Nat.prime_dvd_prime_iff_eq ht prime_17).mp r
        omega
    ·
      have eq : t=311 := (Nat.prime_dvd_prime_iff_eq ht prime_311).mp r
      omega
  ·
    have eq : t=30293 := (Nat.prime_dvd_prime_iff_eq ht prime_30293).mp last
    omega
theorem gap_32 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣32^6*(32-1)+12) : t=5133559 := by
  have decomposition : 32^6*(32-1)+12=2*2*1621*5133559 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
        omega
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
        omega
    ·
      have eq : t=1621 := (Nat.prime_dvd_prime_iff_eq ht prime_1621).mp r
      omega
  ·
    have eq : t=5133559 := (Nat.prime_dvd_prime_iff_eq ht prime_5133559).mp last
    exact eq
theorem gap_34 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣34^6*(34-1)+12) : False := by
  have decomposition : 34^6*(34-1)+12=2*2*3*3*5*2671*106033 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            rcases ht.dvd_mul.mp l with l|r
            ·
              have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
              omega
            ·
              have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
              omega
          ·
            have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
            omega
        ·
          have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
          omega
      ·
        have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
        omega
    ·
      have eq : t=2671 := (Nat.prime_dvd_prime_iff_eq ht prime_2671).mp r
      omega
  ·
    have eq : t=106033 := (Nat.prime_dvd_prime_iff_eq ht prime_106033).mp last
    omega
theorem gap_36 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣36^6*(36-1)+12) : t=86971897 := by
  have decomposition : 36^6*(36-1)+12=2*2*3*73*86971897 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
          omega
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
          omega
      ·
        have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
        omega
    ·
      have eq : t=73 := (Nat.prime_dvd_prime_iff_eq ht prime_73).mp r
      omega
  ·
    have eq : t=86971897 := (Nat.prime_dvd_prime_iff_eq ht prime_86971897).mp last
    exact eq
theorem gap_38 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣38^6*(38-1)+12) : False := by
  have decomposition : 38^6*(38-1)+12=2*2*5*7*18121*43913 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
            omega
          ·
            have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
            omega
        ·
          have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
          omega
      ·
        have eq : t=7 := (Nat.prime_dvd_prime_iff_eq ht prime_7).mp r
        omega
    ·
      have eq : t=18121 := (Nat.prime_dvd_prime_iff_eq ht prime_18121).mp r
      omega
  ·
    have eq : t=43913 := (Nat.prime_dvd_prime_iff_eq ht prime_43913).mp last
    omega
theorem gap_40 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣40^6*(40-1)+12) : t=700631579 := by
  have decomposition : 40^6*(40-1)+12=2*2*3*19*700631579 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
          omega
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
          omega
      ·
        have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
        omega
    ·
      have eq : t=19 := (Nat.prime_dvd_prime_iff_eq ht prime_19).mp r
      omega
  ·
    have eq : t=700631579 := (Nat.prime_dvd_prime_iff_eq ht prime_700631579).mp last
    exact eq
theorem gap_42 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣42^6*(42-1)+12) : t=18754191793 := by
  have decomposition : 42^6*(42-1)+12=2*2*3*18754191793 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
        omega
      ·
        have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
        omega
    ·
      have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
      omega
  ·
    have eq : t=18754191793 := (Nat.prime_dvd_prime_iff_eq ht prime_18754191793).mp last
    exact eq
theorem gap_44 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣44^6*(44-1)+12) : t=1082581 := by
  have decomposition : 44^6*(44-1)+12=2*2*5*14411*1082581 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
          omega
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
          omega
      ·
        have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
        omega
    ·
      have eq : t=14411 := (Nat.prime_dvd_prime_iff_eq ht prime_14411).mp r
      omega
  ·
    have eq : t=1082581 := (Nat.prime_dvd_prime_iff_eq ht prime_1082581).mp last
    exact eq
theorem gap_46 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣46^6*(46-1)+12) : False := by
  have decomposition : 46^6*(46-1)+12=2*2*3*17*19*1321*83267 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          rcases ht.dvd_mul.mp l with l|r
          ·
            rcases ht.dvd_mul.mp l with l|r
            ·
              have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
              omega
            ·
              have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
              omega
          ·
            have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
            omega
        ·
          have eq : t=17 := (Nat.prime_dvd_prime_iff_eq ht prime_17).mp r
          omega
      ·
        have eq : t=19 := (Nat.prime_dvd_prime_iff_eq ht prime_19).mp r
        omega
    ·
      have eq : t=1321 := (Nat.prime_dvd_prime_iff_eq ht prime_1321).mp r
      omega
  ·
    have eq : t=83267 := (Nat.prime_dvd_prime_iff_eq ht prime_83267).mp last
    omega
theorem gap_48 (t : ℕ) (ht : t.Prime) (large : 500000<t)
    (dvd : t∣48^6*(48-1)+12) : t=9580629197 := by
  have decomposition : 48^6*(48-1)+12=2*2*3*5*9580629197 := by norm_num
  rw [decomposition] at dvd
  rcases ht.dvd_mul.mp dvd with left|last
  ·
    rcases ht.dvd_mul.mp left with l|r
    ·
      rcases ht.dvd_mul.mp l with l|r
      ·
        rcases ht.dvd_mul.mp l with l|r
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp l
          omega
        ·
          have eq : t=2 := (Nat.prime_dvd_prime_iff_eq ht prime_2).mp r
          omega
      ·
        have eq : t=3 := (Nat.prime_dvd_prime_iff_eq ht prime_3).mp r
        omega
    ·
      have eq : t=5 := (Nat.prime_dvd_prime_iff_eq ht prime_5).mp r
      omega
  ·
    have eq : t=9580629197 := (Nat.prime_dvd_prime_iff_eq ht prime_9580629197).mp last
    exact eq
end NegativeSmall
#print axioms NegativeSmall.gap_2
#print axioms NegativeSmall.gap_4
#print axioms NegativeSmall.gap_6
#print axioms NegativeSmall.gap_8
#print axioms NegativeSmall.gap_10
#print axioms NegativeSmall.gap_12
#print axioms NegativeSmall.gap_14
#print axioms NegativeSmall.gap_16
#print axioms NegativeSmall.gap_18
#print axioms NegativeSmall.gap_20
#print axioms NegativeSmall.gap_22
#print axioms NegativeSmall.gap_24
#print axioms NegativeSmall.gap_26
#print axioms NegativeSmall.gap_28
#print axioms NegativeSmall.gap_30
#print axioms NegativeSmall.gap_32
#print axioms NegativeSmall.gap_34
#print axioms NegativeSmall.gap_36
#print axioms NegativeSmall.gap_38
#print axioms NegativeSmall.gap_40
#print axioms NegativeSmall.gap_42
#print axioms NegativeSmall.gap_44
#print axioms NegativeSmall.gap_46
#print axioms NegativeSmall.gap_48
