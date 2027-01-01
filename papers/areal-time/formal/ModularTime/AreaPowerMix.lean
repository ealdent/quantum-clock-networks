import ModularTime.AreaSpread

/-! Convexity in squared separation survives both infima, over the
common calibration and the coordinate-wise log gain intervals. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Finset Cov Set
set_option maxHeartbeats 950000

variable {x y a b t d h : ℝ}

theorem rms_toll (hh : 0 ≤ h) (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (he : d^2 = (1-t)*x^2+t*y^2) (u v : ℝ) :
    toll (box |(1-t)*x/d*u+t*y/d*v| h) ≤
      (1-t)*toll (box |u| h)+t*toll (box |v| h) := by
  obtain ⟨ha,hb,hs,_⟩ := rms_weights ht hx hy hd he
  have h0 (z : ℝ) : 0 ≤ rootGap (box |z| h) :=
    mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr
      (div_nonneg (le_max_right _ _) (by norm_num)))
  have hid (z : ℝ) : toll z = rootGap z^2 := (rootGap_sq _).symm
  rw [hid,hid,hid]
  exact (pow_le_pow_left₀ (h0 _) (clipped_mix hh ha hb hs) 2).trans (rms_bound ht hd he)

variable {I : Type*} [Fintype I] {w ε : I → ℝ}

theorem mix_bill (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ ε i)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (he : d^2 = (1-t)*x^2+t*y^2) (u v : I → ℝ) (p q : ℝ) :
    bill w (fun i => (1-t)*x/d*u i+t*y/d*v i) ε ((1-t)*x/d*p+t*y/d*q) ≤
      (1-t)*bill w u ε p + t*bill w v ε q := by
  unfold bill
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show (1-t)*x/d*u i+t*y/d*v i-((1-t)*x/d*p+t*y/d*q) =
    (1-t)*x/d*(u i-p)+t*y/d*(v i-q) by ring]
  linarith only [mul_le_mul_of_nonneg_left (rms_toll (hh i) ht hx hy hd he (u i-p) (v i-q)) (hw i)]

theorem mix_center [Nonempty I] (hw : ∀ i, 0 ≤ w i) (hh : ∀ i, 0 ≤ ε i)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (he : d^2 = (1-t)*x^2+t*y^2) (u v z : I → ℝ) (p q : ℝ)
    (hu : ∀ i j, |z i-z j| ≤ |((1-t)*x/d*u i+t*y/d*v i)-((1-t)*x/d*u j+t*y/d*v j)|) :
    ∃ c, bill w z ε c ≤ (1-t)*bill w u ε p + t*bill w v ε q := by
  obtain ⟨c,hc⟩ := contract (ℓ:=fun i => (1-t)*x/d*u i+t*y/d*v i) hw hu
    ((1-t)*x/d*p+t*y/d*q) ε
  exact ⟨c,hc.trans (mix_bill hw hh ht hx hy hd he u v p q)⟩

end ModularTime.Gowdy.Shared
