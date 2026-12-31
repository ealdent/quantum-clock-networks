import GraphKinematicsModes

/-! # Correlating opposite rays with a fixed frequency offset -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Marker
variable {a b z u v : ℕ → ℂ}

theorem product_limit (ha : Summable a) (hb : Summable b)
    (hz : ∀ i, ‖z i‖ = 1) (hinj : Function.Injective z)
    (hu : Tendsto (fun n => u n - atoms a (fun i => (z i)⁻¹) n) atTop (𝓝 0))
    (hv : Tendsto (fun n => v n - atoms b z n) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ n, ‖v n‖ ≤ B) :
    Tendsto (mean (fun n => u n * v n)) atTop (𝓝 (∑' i, a i * b i)) := by
  let U (n i : ℕ) := a i * (v n / (z i)^n)
  have hU (n i : ℕ) : ‖U n i‖ ≤ ‖a i‖ * B := by
    simp only [U,norm_mul,norm_div,norm_pow,hz,one_pow,div_one]
    exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
  have h₀ (i : ℕ) : Tendsto (mean (fun n => U n i)) atTop (𝓝 (a i * b i)) := by
    refine ((signal hb hz hinj i hv).const_mul (a i)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [mean,U,←Finset.mul_sum,Complex.real_smul,mul_left_comm (a i)]
  have h₁ := sum_limit (g:=fun n i => mean (fun k => U k i) n) (ha.norm.mul_right B)
    (fun n i => mean_bound (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hB 0)))
      (fun k => hU k i) n) h₀
  have h₂ : Tendsto (mean (fun n => atoms a (fun i => (z i)⁻¹) n * v n)) atTop
      (𝓝 (∑' i, a i * b i)) := by
    refine h₁.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [mean]
    simp only [Complex.real_smul]
    rw [tsum_mul_left, Summable.tsum_finsetSum (f:=U)
      (fun k _ => Summable.of_norm_bounded (ha.norm.mul_right B) (hU k))]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [atoms,←tsum_mul_right]
    apply tsum_congr
    intro i
    unfold U
    rw [inv_pow,div_eq_mul_inv,mul_assoc,mul_comm _ (v k)]
  have h₃ := hu.zero_mul_isBoundedUnder_le (g:=v) ⟨B,eventually_map.mpr (Eventually.of_forall hB)⟩
  have ht := h₂.add h₃.cesaro_smul
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [mean]
  rw [←smul_add,←Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [sub_mul,add_sub_cancel]

theorem twist (ha : Summable a) (hz : ∀ i, ‖z i‖ = 1) (m : ℕ) :
    Summable (fun i => a i * z i ^ m) :=
  Summable.of_norm_bounded ha.norm fun i => by simp [hz]

theorem product_sum (ha : Summable a) (hb : Summable b) :
    Summable (fun i => a i * b i) := by
  refine Summable.of_norm_bounded (ha.norm.mul_right (∑' i, ‖b i‖)) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb.norm.le_tsum i fun _ _ => norm_nonneg _) (norm_nonneg _)

theorem atoms_zero (ha : Summable a) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (h : ∀ m, atoms a z m = 0) (i : ℕ) :
    a i = 0 := by
  have ht := extract ha hz hinj i
  unfold mean at ht
  simp only [h,zero_div,Finset.sum_const_zero,smul_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Marker
#print axioms Marker.product_limit
#print axioms Marker.atoms_zero
end ADM.GraphKinematics
