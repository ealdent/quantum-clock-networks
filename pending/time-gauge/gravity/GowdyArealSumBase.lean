import GowdyHistoryAction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Direct integrals of contractions on the log-scale line

The fibres need no countable basis. Joint continuity of the action,
rather than continuity in operator norm, suffices for measurability.
-/
noncomputable section
namespace ADM.Gowdy.ArealSum
open History MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Strong continuity of a family of contractions implies joint continuity. -/
theorem joint_of_strong {ι : Type*} [TopologicalSpace ι] (A : ι → E →L[ℂ] E)
    (h : ∀ v, Continuous (fun i => A i v)) (hb : ∀ i v, ‖A i v‖ ≤ ‖v‖) :
    Continuous (fun p : ι × E => A p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  have a : Tendsto (fun p : ι × E => p.2) (𝓝 (t,x)) (𝓝 x) := continuous_snd.tendsto _
  have b : Tendsto (fun p : ι × E => A p.1 x) (𝓝 (t,x)) (𝓝 (A t x)) :=
    ((h x).comp continuous_fst).tendsto _
  have c := (tendsto_iff_dist_tendsto_zero.mp a).add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [add_zero] at c
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) c
  refine (dist_triangle (A p.1 p.2) (A p.1 x) (A t x)).trans (add_le_add ?_ le_rfl)
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact hb _ _

theorem norm_sq_integral (x : Kin E) : ‖x‖ ^ 2 = ∫ l : ℝ, ‖x l‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner x x)]
  simp only [inner_self_eq_norm_sq]

section Operator

variable (A : ℝ → E →L[ℂ] E)
  (h : Continuous (fun p : ℝ × E => A p.1 p.2)) (hb : ∀ l v, ‖A l v‖ ≤ ‖v‖)

include h hb in
private theorem mem (x : Kin E) :
    MemLp (fun l => A l (x l)) 2 (volume : Measure ℝ) :=
  (Lp.memLp x).of_le (h.comp_stronglyMeasurable
    (stronglyMeasurable_id.prodMk (Lp.stronglyMeasurable x))).aestronglyMeasurable
      (ae_of_all _ fun l => hb l (x l))

private def applySection (x : Kin E) : Kin E := (mem A h hb x).toLp _

private theorem applySection_ae (x : Kin E) :
    ⇑(applySection A h hb x) =ᵐ[volume] fun l => A l (x l) :=
  (mem A h hb x).coeFn_toLp

private def linear : Kin E →ₗ[ℂ] Kin E where
  toFun := applySection A h hb
  map_add' x y := by
    apply Lp.ext
    filter_upwards [applySection_ae A h hb (x+y),applySection_ae A h hb x,
      applySection_ae A h hb y,Lp.coeFn_add x y,
      Lp.coeFn_add (applySection A h hb x) (applySection A h hb y)] with l hz hx hy hu hv
    simp only [hz,hu,hv,Pi.add_apply,hx,hy,map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [applySection_ae A h hb (c • x),applySection_ae A h hb x,
      Lp.coeFn_smul c x,Lp.coeFn_smul c (applySection A h hb x)] with l hz hx hu hv
    simp only [hz,hu,hv,Pi.smul_apply,hx,map_smul,RingHom.id_apply]

/-- A bounded operator on all sections, acting independently at each log scale. -/
def contract : Kin E →L[ℂ] Kin E :=
  (linear A h hb).mkContinuous 1 (by
    intro x
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [applySection_ae A h hb x] with l hl
    exact (congrArg norm hl).trans_le (hb l (x l)))

theorem contract_ae (x : Kin E) :
    ⇑(contract A h hb x) =ᵐ[volume] fun l => A l (x l) :=
  applySection_ae A h hb x

theorem contract_bound : ‖contract A h hb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [contract_ae A h hb x] with l hl
  rw [hl]
  exact hb _ _

theorem contract_bound_of_le {c : ℝ} (hc : 0 ≤ c) (ha : ∀ l, ‖A l‖ ≤ c) :
    ‖contract A h hb‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [contract_ae A h hb x] with l hl
  rw [hl]
  exact ((A l).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha l) (norm_nonneg _))

theorem contract_inner (x y : Kin E) :
    ⟪x,contract A h hb y⟫_ℂ = ∫ l : ℝ, ⟪x l,A l (y l)⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [contract_ae A h hb y] with l hl
  rw [hl]

theorem contract_symmetric (hs : ∀ l v w, ⟪A l v,w⟫_ℂ = ⟪v,A l w⟫_ℂ)
    (x y : Kin E) : ⟪contract A h hb x,y⟫_ℂ = ⟪x,contract A h hb y⟫_ℂ := by
  rw [contract_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [contract_ae A h hb x] with l hl
  rw [hl,hs]

theorem contract_norm_sq (x : Kin E) :
    ‖contract A h hb x‖ ^ 2 = ∫ l : ℝ, ‖A l (x l)‖^2 := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [contract_ae A h hb x] with l hl
  rw [hl]

theorem contract_error_sq (c : ℂ) (x : Kin E) :
    ‖contract A h hb x - c • x‖ ^ 2 = ∫ l : ℝ, ‖A l (x l) - c • x l‖^2 := by
  rw [norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (contract A h hb x) (c • x),contract_ae A h hb x,
    Lp.coeFn_smul c x] with l hl hq hr
  rw [hl,Pi.sub_apply,hq,hr,Pi.smul_apply]

end Operator

#print axioms joint_of_strong
#print axioms norm_sq_integral
#print axioms contract
#print axioms contract_ae
#print axioms contract_bound
#print axioms contract_bound_of_le
#print axioms contract_inner
#print axioms contract_symmetric
#print axioms contract_norm_sq
#print axioms contract_error_sq

end ADM.Gowdy.ArealSum
