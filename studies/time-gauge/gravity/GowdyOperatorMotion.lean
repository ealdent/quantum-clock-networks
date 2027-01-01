import GowdyOperatorTail
import GowdyOperatorPath

/-!
# Norm and weak derivative obstructions on a dense common physical core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos)

/-- Values outside positive areas are a zero extension for the sole purpose
of taking ordinary derivatives at interior positive areas. -/
def motion (s a t : ℝ) : test →ₗ[ℂ] fixed :=
  if h : 0 < s ∧ 0 < a ∧ 0 < t then (accumulated h.1 h.2.1 h.2.2).evaluate else 0

variable {s a t : ℝ}

theorem motion_eq (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    motion s a t = (accumulated hs ha ht).evaluate :=
  dif_pos ⟨hs,ha,ht⟩

def corrected (s a : ℝ) (x : test) (c : ℝ → ℂ) (t : ℝ) :=
  motion s a t x + c t • x.val

theorem coefficient_empty (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (hx : ‖x.val‖ = 1) (c : ℝ → ℂ) {i : ℕ} (hi : EmptyAt x i) :
    ⟪insertPair i x.val,corrected s a x c t⟫_ℂ = 2 * (integrated (freq i) s a t).pair := by
  rw [corrected,motion_eq hs ha ht,inner_add_right,inner_smul_right,hi.orthogonal,
    hi.amplitude,inner_self_eq_norm_sq_to_K,hx]
  simp only [RCLike.ofReal_one,one_pow,mul_one,mul_zero,add_zero]
  rfl

theorem coefficient_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (hx : ‖x.val‖ = 1) (c : ℝ → ℂ) {i : ℕ} (hi : EmptyAt x i) :
    HasDerivAt (fun u => ⟪insertPair i x.val,corrected s a x c u⟫_ℂ)
      (2 * (raw (freq i) s t).pair) t := by
  refine ((integrated_pair_deriv (freq_pos i) s ha ht).const_mul 2).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  exact coefficient_empty hs ha hu hx c hi

theorem slope_pair (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (hx : ‖x.val‖ = 1) (c : ℝ → ℂ) {i : ℕ} (hi : EmptyAt x i) :
    Tendsto (fun u => ⟪insertPair i x.val,slope (corrected s a x c) t u⟫_ℂ)
      (𝓝[≠] t) (𝓝 (2 * (raw (freq i) s t).pair)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp (coefficient_deriv hs ha ht hx c hi)).congr'
    (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [slope_def_module,slope_def_module,←Complex.coe_smul (u-t)⁻¹,←Complex.coe_smul (u-t)⁻¹,
    inner_smul_right,inner_sub_right,smul_eq_mul]

theorem corrected_no_weak_derivative (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (hx : ‖x.val‖ = 1) (c : ℝ → ℂ) :
    ¬∃ v : fixed, ∀ w : fixed, HasDerivAt (fun u => ⟪w,corrected s a x c u⟫_ℂ) ⟪w,v⟫_ℂ t := by
  rintro ⟨v,hv⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (empty_tail x)
  have he := (inserted_orthonormal x hx N hN).inner_products_summable v
  apply pair_not_summable hs ht
  apply (summable_nat_add_iff N).mp
  refine (he.mul_left (1/4:ℝ)).congr fun i => ?_
  dsimp only
  rw [(hv _).unique (coefficient_deriv hs ha ht hx c (hN _ (Nat.le_add_left N i))),
    norm_mul,Complex.norm_ofNat]
  ring

theorem corrected_slope_diverges (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (hx : ‖x.val‖ = 1) (c : ℝ → ℂ) :
    Tendsto (fun u => ‖slope (corrected s a x c) t u‖) (𝓝[≠] t) atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (empty_tail x)
  have h : ¬ Summable (fun i => ‖2 * (raw (freq (i+N)) s t).pair‖^2) := by
    intro h
    apply pair_not_summable hs ht
    apply (summable_nat_add_iff N).mp
    refine (h.mul_left (1/4:ℝ)).congr fun i => ?_
    dsimp only
    rw [norm_mul,Complex.norm_ofNat]
    ring
  have he := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => sq_nonneg _)).mp h
  refine tendsto_atTop.mpr fun C => ?_
  obtain ⟨M,hM⟩ := (he.eventually (eventually_gt_atTop (C^2))).exists
  have hf : Tendsto (fun u => ∑ i ∈ range M,
      ‖⟪insertPair (i+N) x.val,slope (corrected s a x c) t u⟫_ℂ‖^2)
      (𝓝[≠] t) (𝓝 (∑ i ∈ range M, ‖2 * (raw (freq (i+N)) s t).pair‖^2)) :=
    tendsto_finset_sum _ (fun i _ =>
      (slope_pair hs ha ht hx c (hN _ (Nat.le_add_left N i))).norm.pow 2)
  filter_upwards [hf.eventually (lt_mem_nhds hM)] with u hu
  exact le_of_sq_le_sq ((le_of_lt hu).trans
    ((inserted_orthonormal x hx N hN).sum_inner_products_le _)) (norm_nonneg _)

theorem motion_not_differentiable (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (hx : ‖x.val‖ = 1) :
    ¬DifferentiableAt ℝ (fun u => motion s a u x) t := by
  intro h
  have e := corrected_slope_diverges hs ha ht hx (fun _ => 0)
  have h0 : corrected s a x (fun _ => 0) = fun u => motion s a u x := by
    funext u
    rw [corrected,zero_smul,add_zero]
  rw [h0] at e
  exact not_tendsto_nhds_of_tendsto_atTop e _
    (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).norm

#print axioms motion_eq
#print axioms coefficient_empty
#print axioms coefficient_deriv
#print axioms slope_pair
#print axioms corrected_no_weak_derivative
#print axioms corrected_slope_diverges
#print axioms motion_not_differentiable
end ADM.Gowdy.Operator
