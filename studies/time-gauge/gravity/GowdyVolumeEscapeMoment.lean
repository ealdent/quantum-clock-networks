import GowdyVolumeEscapeCollapse
import GowdyVolumeGraphBand

/-! # Minimum absolute scale momentum for two localized slices -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {s : ι → ℝ} {a b l r ε D : ℝ}

open ArealWindow
section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem cut_pythagoras (R : ℝ) (x : Kin F) : ‖x - cut R x‖^2 = ‖x‖^2 - ‖cut R x‖^2 := by
  have he : ⟪cut R x,cut R x⟫_ℂ = ⟪x,cut R x⟫_ℂ := by
    unfold cut
    rw [event_inner,event_idem]
  rw [norm_sub_sq (𝕜 := ℂ),← he,inner_self_eq_norm_sq]
  ring

theorem tail_moment (R : ℝ) (x : Kin F) (hi : Integrable (fun k => |k| * ‖x k‖^2)) :
    R * ‖x - cut R x‖^2 ≤ ∫ k, |k| * ‖x k‖^2 := by
  have h : R * ‖x‖^2 ≤ (∫ k, |k| * ‖x k‖^2) + R * ‖cut R x‖^2 :=
    VolumeGraph.moment_bound R x hi
  rw [cut_pythagoras,mul_sub]
  exact sub_le_iff_le_add.mpr h
end

omit [∀ i, CompleteSpace (E i)] in
theorem subcritical_of_moment (hs : Tendsto s u atTop)
    (hi : ∀ᶠ i in u, Integrable (fun k => |k| * ‖X i k‖^2))
    (hm : Tendsto (fun i => (∫ k, |k| * ‖X i k‖^2) / s i) u (𝓝 0)) :
    Subcritical u s X := by
  intro d hd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hi,
    hm.eventually_lt_const (show 0 < d*ε^2 by positivity)] with i h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  by_contra! h
  have ht := (div_lt_iff₀ h₁).mp h₃
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2)
    (show 0 ≤ d*s i by positivity)
  exact ht.not_ge ((show d*ε^2*s i = d*s i*ε^2 by ring).le.trans
    (hh.trans (tail_moment (d*s i) (X i) h₂)))

omit [∀ i, CompleteSpace (E i)] in
theorem tight_of_moment (hi : ∀ᶠ i in u, Integrable (fun k => |k| * ‖X i k‖^2))
    {B : ℝ} (hm : ∀ᶠ i in u, (∫ k, |k| * ‖X i k‖^2) ≤ B) : ScaleTight u X := by
  intro ε hε
  obtain ⟨R,hR,hR'⟩ := exists_gt (max 0 (B / ε^2)) |>.imp fun _ h => max_lt_iff.mp h
  refine ⟨R,hR,?_⟩
  filter_upwards [hi,hm] with i h₁ h₂
  by_contra! h
  exact ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hR').not_ge
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) hR.le).trans
      ((tail_moment R (X i) h₁).trans h₂))

theorem linear_cost (hg : Grows u s A) (hs : Tendsto s u atTop) (hab : a < b)
    (hx : ∀ᶠ i in u, ‖X i‖ = 1) (hl : LowerTight u A X a) (hr : UpperTight u A X b)
    (hi : ∀ᶠ i in u, Integrable (fun k => |k| * ‖X i k‖^2)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in u, d*s i ≤ ∫ k, |k| * ‖X i k‖^2 := by
  obtain ⟨d,hd,ht⟩ := two_slices hg hs hab hx hl hr
  refine ⟨d/256,by positivity,?_⟩
  filter_upwards [ht,hi,hs.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃
  rw [show d/256*s i = d*s i*(1/16)^2 by ring]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₁ 2)
    (by positivity : 0 ≤ d*s i)).trans (tail_moment _ _ h₂)

#print axioms cut_pythagoras
#print axioms tail_moment
#print axioms subcritical_of_moment
#print axioms tight_of_moment
#print axioms linear_cost

end ADM.Gowdy.VolumeEscape
