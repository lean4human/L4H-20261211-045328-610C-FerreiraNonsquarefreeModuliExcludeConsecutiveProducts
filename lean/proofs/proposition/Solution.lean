-- trureturing-ref: ced0b1c2694f8da0f7be32f0f45d6bb0c8b1da8e
import Target
import D5.S3.ArithSums.FerreiraOddPowerResidueRadical

open Pell UniqueFactorizationMonoid
open D5.S3.ArithSums.FerreiraOddPowerResidueRadical

theorem fundamentalRad (r : ℤ) (hr : 1 < r) :
    IsFundamental (Solution₁.mk (d := 4*r*(r-1)) (2*r-1) 1 (by ring)) := by
  refine ⟨show 1 < 2*r-1 by omega, show (0 : ℤ) < 1 by decide, ?_⟩
  intro b hb
  change 2*r-1 ≤ b.x
  have hD : 0 < 4*r*(r-1) := by
    have : 0 < r-1 := by omega
    positivity
  have hy := Solution₁.y_ne_zero_of_one_lt_x hb
  have hy2 : 1 ≤ b.y ^ 2 := by
    have := sq_pos_of_ne_zero hy
    omega
  nlinarith [b.prop, mul_le_mul_of_nonneg_left hy2 hD.le]

theorem pellOdd (r A B : ℤ) (hr : 1 < r) (hp : 0 < A) (hb : 1 < B) (ho : Odd B)
    (hdiv : ∃ m : ℕ, B ∣ r ^ m) (h : A^2 - 4*r*(r-1)*B^2 = 1) : False := by
  let z := Solution₁.mk (d := 4*r*(r-1)) (2*r-1) 1 (by ring)
  let w := Solution₁.mk (d := 4*r*(r-1)) A B h
  have hf : IsFundamental z := fundamentalRad r hr
  obtain ⟨j,hj⟩ := hf.eq_pow_of_nonneg (a := w) hp (show (0:ℤ) ≤ B by omega)
  have ey : B = (z ^ j).y := congrArg Solution₁.y hj
  rcases Nat.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [pow_add, Solution₁.y_mul] at ey
    obtain ⟨c,hc⟩ := ho
    rw [mul_comm (z ^ k).y] at ey
    omega
  · let u := (z ^ k).x
    let v := (z ^ k).y
    have eu : u^2 - 4*r*(r-1)*v^2 = 1 := (z ^ k).prop
    have hu : 0 < u := Solution₁.x_pow_pos hf.x_pos k
    have hv : 0 ≤ v := by
      cases k with
      | zero => simp [v]
      | succ k => exact (Solution₁.y_pow_succ_pos hf.x_pos hf.2.1 k).le
    -- An odd power is the fundamental unit times a square.
    -- Its first factor below is coprime to every prime in the modulus.
    have fac : B = (u + 2*r*v)*(u + (2*r-2)*v) := by
      rw [two_mul, pow_succ, pow_add, Solution₁.y_mul, Solution₁.x_mul, Solution₁.y_mul] at ey
      change B = (u*u+4*r*(r-1)*(v*v))*1+(u*v+v*u)*(2*r-1) at ey
      rw [ey]
      ring
    have hcop : IsCoprime (u + 2*r*v) r := by
      refine ⟨u - 2*r*v, 4*v^2, ?_⟩
      linear_combination eu
    obtain ⟨m,hm⟩ := hdiv
    have dd : u + 2*r*v ∣ (1 : ℤ) := by
      obtain ⟨a,b,e⟩ := (hcop.pow_right : IsCoprime (u + 2*r*v) (r ^ m))
      rw [← e]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right
        (dvd_trans (show u + 2*r*v ∣ B from ⟨_, fac⟩) hm) _)
    have l := Int.le_of_dvd (by decide : (0:ℤ)<1) dd
    have vz : v = 0 := by nlinarith
    rw [vz] at fac eu
    nlinarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let m := 2*n+1
  let r := radical m
  let d := m/r
  change ¬ Squarefree m → ∀ x : ℕ, 0 < x → a n ≠ x * (x-1)
  intro hns x hx heq
  have hm : 1 < m := by unfold m; omega
  have hr : 1 < r := Nat.one_lt_radical_iff.mpr hm
  have hrd : r*d = m := Nat.mul_div_cancel' radical_dvd_self
  have hd : 1 < d := by
    by_contra! h
    have dp : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < m) radical_dvd_self)
      (Nat.radical_pos m)
    have d1 : d = 1 := le_antisymm h dp
    rw [d1, mul_one] at hrd
    have sf : Squarefree r := squarefree_radical
    rw [hrd] at sf
    exact hns sf
  have dvd : d ∣ m := ⟨r, by rw [mul_comm, hrd]⟩
  have oddD : Odd d := Odd.of_dvd_nat (show Odd m from ⟨n,rfl⟩) dvd
  have hpow : d ∣ r^m := dvd.trans (Nat.dvd_radical_pow_self (by omega : m ≠ 0))
  have hsum : r * (x*(x-1)) + m^2 = r * m^2 := by
    obtain ⟨hpos,hform⟩ := result n hn
    have h : (r : ℚ) * ((m : ℚ)^2 - (a n : ℚ)) = (m : ℚ)^2 :=
      (eq_div_iff hpos.ne').mp hform
    rw [heq] at h
    rw [Nat.cast_mul] at h
    have e : (r : ℚ) * ((x : ℚ) * (↑(x-1 : ℕ) : ℚ)) + (m : ℚ)^2 = (r : ℚ) * (m : ℚ)^2 := by
      linear_combination -h
    exact_mod_cast e
  have reduced : x*(x-1) + r*d^2 = r^2*d^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < r)
    rw [← hrd] at hsum
    linear_combination hsum
  have e : (x : ℤ) * ((x : ℤ)-1) + r*(d : ℤ)^2 = (r : ℤ)^2*d^2 := by
    have h : (x : ℤ) * (↑(x-1 : ℕ) : ℤ) + r*(d : ℤ)^2 = (r : ℤ)^2*d^2 := by
      exact_mod_cast reduced
    rwa [Nat.cast_sub hx, Nat.cast_one] at h
  apply pellOdd (r : ℤ) (2*x-1) d (by omega) (by omega) (by omega)
  · exact_mod_cast oddD
  · exact ⟨m, by exact_mod_cast hpow⟩
  · linear_combination 4 * e
