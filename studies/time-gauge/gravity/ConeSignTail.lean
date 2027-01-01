import ConeSign
import VolumeClock

/-! # Equality of half-line probability laws fixes the normalized modulus -/
noncomputable section
namespace ADM.Cone.Volume
open KG MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 950000

variable {g f : ℝ → ℂ} {A B : ℝ}

private theorem interval_tail_sub {F : ℝ → ℝ} (hF : Integrable F) (x y : ℝ) :
    (∫ u in x..y, F u) = (∫ u in Ioi x, F u) - (∫ u in Ioi y, F u) := by
  have ord (a b : ℝ) (hab : a ≤ b) :
      (∫ u in a..b, F u) = (∫ u in Ioi a, F u) - (∫ u in Ioi b, F u) := by
    have hd : Disjoint (Ioc a b) (Ioi b) :=
      disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
    have hu := setIntegral_union hd measurableSet_Ioi hF.integrableOn hF.integrableOn
    rw [Ioc_union_Ioi_eq_Ioi hab] at hu
    rw [intervalIntegral.integral_of_le hab, hu, add_sub_cancel_right]
  rcases le_total x y with h|h
  · exact ord x y h
  · rw [intervalIntegral.integral_symm, ord y x h, neg_sub]

theorem tail_deriv (hg : Continuous g) (sg : HasCompactSupport g) (x : ℝ) :
    HasDerivAt (tail g) (-(‖g x‖^2)/mass g) x := by
  have h := (((hg.norm.pow 2).integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub
    (∫ u in Ioi (0:ℝ), ‖g u‖^2)).div_const (mass g)
  have e : (fun r : ℝ =>
      ((∫ u in Ioi (0:ℝ), ‖g u‖^2) - (∫ u in (0:ℝ)..r, ‖g u‖^2))/mass g) = tail g := by
    funext r
    rw [interval_tail_sub (norm_integrable hg sg), sub_sub_cancel]
    rfl
  rwa [e] at h

theorem norm_ratio_of_tail_eq (hf : Continuous f) (sf : HasCompactSupport f)
    (ef : RightEdge f A) (hg : Continuous g) (sg : HasCompactSupport g) (eg : RightEdge g B)
    (he : tail f = tail g) (x : ℝ) :
    ‖f x‖ = Real.sqrt (mass f / mass g) * ‖g x‖ := by
  have hmf := mass_pos hf sf ef
  have hmg := mass_pos hg sg eg
  have h1 := tail_deriv hf sf x
  rw [he] at h1
  have h := h1.unique (tail_deriv hg sg x)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp at h ⊢
  linarith only [h]

#print axioms tail_deriv
#print axioms norm_ratio_of_tail_eq
end ADM.Cone.Volume
