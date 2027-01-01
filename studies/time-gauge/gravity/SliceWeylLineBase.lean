import SliceWeylParity

/-! # Bohr averages of free radiative Hilbert space matrix coefficients -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- The plus sign in the probing exponential extracts Eᵧ−Eₓ from two energy eigenvectors. -/
def coefficient (freq : ℝ) (A : Pair.Op Space) (x y : Space) (T : ℝ) : ℂ :=
  (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, phase (freq*t) * ⟪flow t x,A (flow t y)⟫_ℂ

private theorem matrix_cont {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : ℝ → Pair.Op E} (hu : GroupLaw U)
    (freq : ℝ) (A : Pair.Op E) (x y : E) :
    Continuous (fun t : ℝ => phase (freq*t) * ⟪U t x,A (U t y)⟫_ℂ) := by
  have hc (v : E) : Continuous (fun t => U t v) := hu.joint.comp (continuous_id.prodMk continuous_const)
  refine Continuous.mul ?_ ((hc x).inner (A.continuous.comp (hc y)))
  unfold phase
  fun_prop

theorem matrix_continuous (freq : ℝ) (A : Pair.Op Space) (x y : Space) :
    Continuous (fun t : ℝ => phase (freq*t) * ⟪flow t x,A (flow t y)⟫_ℂ) :=
  matrix_cont flow_law freq A x y

theorem add_left (freq : ℝ) (A : Pair.Op Space) (x y z : Space) (T : ℝ) :
    coefficient freq A (x+y) z T = coefficient freq A x z T + coefficient freq A y z T := by
  simp only [coefficient,map_add,inner_add_left,mul_add]
  rw [intervalIntegral.integral_add ((matrix_continuous freq A x z).intervalIntegrable _ _)
    ((matrix_continuous freq A y z).intervalIntegrable _ _),mul_add]

theorem add_right (freq : ℝ) (A : Pair.Op Space) (x y z : Space) (T : ℝ) :
    coefficient freq A x (y+z) T = coefficient freq A x y T + coefficient freq A x z T := by
  simp only [coefficient,map_add,inner_add_right,mul_add]
  rw [intervalIntegral.integral_add ((matrix_continuous freq A x y).intervalIntegrable _ _)
    ((matrix_continuous freq A x z).intervalIntegrable _ _),mul_add]

theorem flow_norm (t : ℝ) (x : Space) : ‖flow t x‖ = ‖x‖ := by
  rw [← incl.norm_map,flow_apply]
  exact (time t).norm_map (incl x)

theorem bound (freq : ℝ) (A : Pair.Op Space) (x y : Space) (T : ℝ) :
    ‖coefficient freq A x y T‖ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
  have h : ‖∫ t in (0:ℝ)..T, phase (freq*t) * ⟪flow t x,A (flow t y)⟫_ℂ‖ ≤
      (‖A‖ * ‖x‖ * ‖y‖) * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [norm_mul,phase_norm,one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)).trans ?_
    rw [flow_norm,flow_norm]
    exact le_of_eq (by ring)
  by_cases hT : T = 0
  · subst T
    simp only [coefficient,Complex.ofReal_zero,inv_zero,zero_mul,norm_zero]
    positivity
  rw [coefficient,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [sub_zero,mul_comm (‖A‖ * ‖x‖ * ‖y‖),inv_mul_cancel_left₀ (abs_ne_zero.mpr hT)]

/-- Extend a zero-line estimate from the individual summands to any norm-convergent
Hilbert sum. No summability of absolute matrix entries is needed. -/
theorem pass {α : Type} (F : Space → ℝ → ℂ)
    (hadd : ∀ x y T, F (x+y) T = F x T + F y T)
    {C : ℝ} (hb : ∀ x T, ‖F x T‖ ≤ C*‖x‖)
    {f : α → Space} {v : Space} (hs : HasSum f v)
    (h : ∀ i, Tendsto (F (f i)) atTop (𝓝 0)) :
    Tendsto (F v) atTop (𝓝 0) := by
  have fin (s : Finset α) : Tendsto (F (∑ i ∈ s, f i)) atTop (𝓝 0) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have he : F 0 = fun _ => 0 := by
        funext T
        apply norm_le_zero_iff.mp
        simpa using hb 0 T
      rw [Finset.sum_empty,he]
      exact tendsto_const_nhds
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,show F (f i + ∑ j ∈ s, f j) =
          (fun T => F (f i) T + F (∑ j ∈ s, f j) T) from funext (hadd _ _)]
      simpa only [add_zero] using (h i).add ih
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : Tendsto (fun s : Finset α => C * ‖v-∑ i ∈ s, f i‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v)).sub hs).norm.const_mul C
  obtain ⟨s,hs'⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [Metric.tendsto_nhds.mp (fin s) _ (half_pos hε)] with T hT
  rw [dist_zero_right] at hT ⊢
  have e : F v T = F (v-∑ i ∈ s, f i) T + F (∑ i ∈ s, f i) T := by
    rw [← hadd,sub_add_cancel]
  rw [e]
  exact (norm_add_le _ _).trans_lt ((add_lt_add ((hb _ _).trans_lt hs') hT).trans_eq
    (add_halves ε))

#print axioms matrix_continuous
#print axioms bound
#print axioms pass
end ADM.Slice.Tidal.Fock.Line
