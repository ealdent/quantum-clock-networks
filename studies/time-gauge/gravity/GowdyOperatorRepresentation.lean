import GowdyOperatorCutoff
import GowdyOperatorWitness

/-!
# The instantaneous form exists but its representing operator has zero domain
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)
variable {s a t : ℝ}

theorem rate_add (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y z : test) :
    rate s a t x (y+z) = rate s a t x y + rate s a t x z := by
  refine tendsto_nhds_unique (truncate_matrix_limit hs ha ht x (y+z)) ?_
  simp only [map_add,inner_add_right]
  exact (truncate_matrix_limit hs ha ht x y).add (truncate_matrix_limit hs ha ht x z)

theorem rate_smul (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) (c : ℂ) :
    rate s a t x (c • y) = c * rate s a t x y := by
  refine tendsto_nhds_unique (truncate_matrix_limit hs ha ht x (c • y)) ?_
  simp only [map_smul,inner_smul_right]
  exact (truncate_matrix_limit hs ha ht x y).const_mul c

theorem rate_hermitian (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    rate s a t x y = conj (rate s a t y x) := by
  refine tendsto_nhds_unique (truncate_matrix_limit hs ha ht x y) ?_
  refine (Complex.continuous_conj.continuousAt.tendsto.comp
    (truncate_matrix_limit hs ha ht y x)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,inner_conj_symm,truncate_symmetric]

/-- Even if the vector is allowed anywhere in the complete physical Hilbert
space, and tested only against the projected coherent core, no nonzero input
from this core has a vector representing its instantaneous sesquilinear form. -/
theorem rate_representable_iff (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    (∃ v : fixed, ∀ y : test, ⟪y.val,v⟫_ℂ = rate s a t y x) ↔ x = 0 := by
  constructor
  · rintro ⟨v,hv⟩
    by_contra hx
    apply no_test_derivative hs ha ht x hx (fun _ => 0)
    refine ⟨v,fun y => ?_⟩
    rw [hv y]
    simpa only [corrected,zero_smul,add_zero] using rate_deriv hs ha ht y x
  · rintro rfl
    exact ⟨0,fun y => by simp [rate]⟩

theorem no_scalar_repair (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test)
    (hx : x ≠ 0) (c : ℂ) :
    ¬∃ v : fixed, ∀ y : test, ⟪y.val,v⟫_ℂ = rate s a t y x - c * ⟪y.val,x.val⟫_ℂ := by
  rintro ⟨v,hv⟩
  refine hx ((rate_representable_iff hs ha ht x).mp ⟨v + c • x.val,fun y => ?_⟩)
  rw [inner_add_right,inner_smul_right,hv y,sub_add_cancel]

theorem no_cutoff_test_limit (hs : 0 < s) (ht : 0 < t) {x : test}
    (hx : ‖x.val‖ = 1) (c : ℕ → ℂ) :
    ¬∃ v : fixed, ∀ y : test, Tendsto (fun n =>
      ⟪y.val,truncate s t n x - c n • x.val⟫_ℂ) atTop (𝓝 ⟪y.val,v⟫_ℂ) := by
  rintro ⟨v,hv⟩
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have he : ⟪x.val,x.val⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hx]
    norm_num
  have hc : Tendsto c atTop (𝓝 (rate s t t x x - ⟪x.val,v⟫_ℂ)) := by
    refine ((truncate_matrix_limit hs ht ht x x).sub (hv x)).congr' (Eventually.of_forall
      fun i => ?_)
    simp only [inner_sub_right,inner_smul_right,he,mul_one,sub_sub_cancel]
  refine no_scalar_repair hs ht ht x hn (rate s t t x x - ⟪x.val,v⟫_ℂ) ⟨v,fun y => ?_⟩
  apply tendsto_nhds_unique (hv y)
  simp only [inner_sub_right,inner_smul_right]
  exact (truncate_matrix_limit hs ht ht y x).sub (hc.mul_const _)

theorem cutoff_amplitude {x : test} {i : ℕ} (hx : ‖x.val‖ = 1) (hi : EmptyAt x i)
    (s t : ℝ) (N : ℕ) (hN : i < N) (c : ℂ) :
    ⟪insertPair i x.val,truncate s t N x - c • x.val⟫_ℂ = 2 * (raw (freq i) s t).pair := by
  rw [inner_sub_right,inner_smul_right,hi.orthogonal,mul_zero,sub_zero,truncate_apply,inner_sum,
    sum_eq_single_of_mem i (mem_range.mpr hN)]
  · rw [hi.amplitude,inner_self_eq_norm_sq_to_K,hx]
    simp [oscillator,atSite]
  · intro j _ h
    rw [hi.amplitude]
    simp [oscillator,atSite,h.symm,silent_pair]

theorem cutoff_norm_diverges (hs : 0 < s) (ht : 0 < t) {x : test}
    (hx : ‖x.val‖ = 1) (c : ℕ → ℂ) :
    Tendsto (fun n => ‖truncate s t n x - c n • x.val‖) atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (empty_tail x)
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
  obtain ⟨M,hM⟩ := (he.eventually (eventually_ge_atTop (C^2))).exists
  filter_upwards [eventually_ge_atTop (N+M)] with n hn
  have heq : (∑ i ∈ range M,
      ‖⟪insertPair (i+N) x.val,truncate s t n x - c n • x.val⟫_ℂ‖^2) =
      ∑ i ∈ range M, ‖2 * (raw (freq (i+N)) s t).pair‖^2 := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [cutoff_amplitude hx (hN (j+N) (by omega)) s t n (by omega)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact hM.trans (heq.ge.trans ((inserted_orthonormal x hx N hN).sum_inner_products_le _))

#print axioms rate_add
#print axioms rate_smul
#print axioms rate_hermitian
#print axioms rate_representable_iff
#print axioms no_scalar_repair
#print axioms no_cutoff_test_limit
#print axioms cutoff_amplitude
#print axioms cutoff_norm_diverges
end ADM.Gowdy.Operator
