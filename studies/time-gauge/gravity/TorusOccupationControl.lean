import TorusOccupationBounds
import TorusPacketObservables

/-! # Finite-coordinate estimates for arbitrary measurable miss tests -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Occupation
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000
open Packet (Labels Controls)

variable {s : Finset AllMode} {r N : AllMode → ℝ} {U : Set Labels} {h : ℝ}

/-- A product neighborhood of zero constrains only finitely many modes. -/
theorem box_inside (hu : U ∈ 𝓝 (0 : Labels)) :
    ∃ (s : Finset AllMode) (r : AllMode → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : Labels, (∀ i ∈ s, ‖z i‖ < r i) → z ∈ U := by
  rw [nhds_pi] at hu
  obtain ⟨s,V,hv,hsub⟩ := Filter.mem_pi'.mp hu
  choose r hr hb using fun i => Metric.mem_nhds_iff.mp (hv i)
  refine ⟨s,r,hr,fun z hz => hsub fun i hi => hb i ?_⟩
  simpa only [Metric.mem_ball,Pi.zero_apply,dist_zero_right] using hz i hi

private theorem box_majorant (hh : 0 < h) (hr : ∀ i ∈ s, 0 < r i)
    (hu : ∀ z : Labels, (∀ i ∈ s, ‖z i‖ < r i) → z ∈ U)
    {f : Labels → ℝ} (hb : ∀ z, |f z| ≤ 1) (he : ∀ z, Real.sqrt h • z ∈ U → f z = 0)
    (z : Labels) : f z ≤ ∑ i ∈ s, h / (r i)^2 * ‖z i‖^2 := by
  have hp (i : AllMode) (_ : i ∈ s) : 0 ≤ h / (r i)^2 * ‖z i‖^2 := by positivity
  by_cases hz : ∀ i ∈ s, ‖(Real.sqrt h • z) i‖ < r i
  · rw [he z (hu _ hz)]
    exact Finset.sum_nonneg hp
  push_neg at hz
  obtain ⟨i,hi,hfar⟩ := hz
  have hs := pow_le_pow_left₀ (hr i hi).le hfar 2
  rw [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hh.le] at hs
  refine ((le_abs_self _).trans (hb z)).trans (le_trans ?_ (Finset.single_le_sum hp hi))
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (hr i hi) 2),one_mul]
  exact hs

/-- No invariance, cylinder dependence or continuity of the test is needed.
Only the modes in s have to satisfy occupation bounds. -/
theorem test_bound {x : Space} (hh : 0 < h) (hr : ∀ i ∈ s, 0 < r i)
    (hu : ∀ z : Labels, (∀ i ∈ s, ‖z i‖ < r i) → z ∈ U)
    (hm : ∀ i ∈ s, ModeBound x i (N i))
    (f : Labels → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (he : ∀ z, Real.sqrt h • z ∈ U → f z = 0) :
    (⟪x,operator f hf hb x⟫_ℂ).re ≤ ∑ i ∈ s, h / (r i)^2 * (‖x‖^2 + N i) := by
  let F (i : AllMode) (z : Labels) := h / (r i)^2 * (‖z i‖^2 * ‖analyze AllMode x z‖^2)
  have hi (i : AllMode) (hmem : i ∈ s) : Integrable (F i) (law AllMode) :=
    (hm i hmem).moment.1.const_mul _
  rw [diagonal,Complex.ofReal_re]
  refine le_trans (integral_mono (diagonal_integrable f hf hb x) (integrable_finset_sum s hi) ?_) ?_
  · intro z
    have hz := mul_le_mul_of_nonneg_right (box_majorant hh hr hu hb he z)
      (sq_nonneg ‖analyze AllMode x z‖)
    simpa only [Finset.sum_mul,mul_assoc,F] using hz
  · rw [integral_finset_sum s hi]
    apply Finset.sum_le_sum
    intro i hmem
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm i hmem).moment.2 (by positivity)

/-- A quantitative bound uniform over all invariant tests missing U. -/
theorem controls {x : ↥neutral} (hx : ‖x‖ = 1) (hh : 0 < h) (hr : ∀ i ∈ s, 0 < r i)
    (hu : ∀ z : Labels, (∀ i ∈ s, ‖z i‖ < r i) → z ∈ U)
    (hm : ∀ i ∈ s, ModeBound x.val i (N i)) :
    Controls U h (∑ i ∈ s, (h + h * N i) / (r i)^2) x := by
  intro f hf hb _ _ he
  refine (test_bound hh hr hu hm f hf hb he).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Submodule.norm_coe,hx,one_pow]
  ring

#print axioms box_inside
#print axioms test_bound
#print axioms controls

end ADM.Quantum.AntiWick.Infinite.Occupation
