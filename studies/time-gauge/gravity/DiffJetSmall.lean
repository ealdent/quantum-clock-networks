import DiffJetLifts

/-! # Every smooth torus direction is realized by a curve of diffeomorphisms -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

open Set
open scoped NNReal

private theorem periodic_bound {V : Type*} [NormedAddCommGroup V] {f : Point → V}
    (hf : Continuous f) (hp : ∀ i, Function.Periodic f ((2 * Real.pi) • TorusSpace.axis i)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  let L := 2 * Real.pi
  let e := fun i => L • TorusSpace.axis i
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:Point)) (b := fun _ => L)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • e 0 - b • e 1 - c • e 2
  have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) L := by
    fin_cases i
    · simpa [y,e,L,TorusSpace.axis,mul_comm] using Ico_subset_Icc_self ha
    · simpa [y,e,L,TorusSpace.axis,mul_comm] using Ico_subset_Icc_self hb
    · simpa [y,e,L,TorusSpace.axis,mul_comm] using Ico_subset_Icc_self hc
  have h : f y = f x := ((hp 2).sub_zsmul_eq c).trans
    (((hp 1).sub_zsmul_eq b).trans ((hp 0).sub_zsmul_eq a))
  rw [← h]
  exact hC y ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩

theorem derivative_bound (a : Field) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ (vector a) x‖ ≤ C := by
  have hf : ContDiff ℝ 1 (vector a) :=
    (vector_smooth a).of_le (WithTop.coe_le_coe.mpr le_top)
  apply periodic_bound (hf.continuous_fderiv le_rfl)
  intro i x
  have h : Translates (vector a) (vector a) ((2 * Real.pi) • TorusSpace.axis i) 0 :=
    fun y => by rw [vector_period,add_zero]
  exact h.first hf.contDiffAt

/-- An entire open interval around the identity consists of genuine mutually inverse
smooth periodic lifts. No differentiable dependence of the inverse on t is assumed. -/
theorem path_diffeo (a : Field) : ∀ᶠ t : ℝ in 𝓝 0, ∃ b, Inverse (t • a) b := by
  obtain ⟨C,hC⟩ := derivative_bound a
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * C < 1/2 :=
    ((continuous_id.norm.mul continuous_const).continuousAt
      (x := (0:ℝ))).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hc] with t ht
  let δ : ℝ≥0 := ⟨1/2,by norm_num⟩
  have he (x : Point) : ‖fderiv ℝ (lift (t • a)) x - ContinuousLinearMap.id ℝ Point‖ ≤ δ := by
    have hd := ((vector_smooth a).differentiable (WithTop.coe_le_coe.mpr le_top) x).hasFDerivAt
    have hs : HasFDerivAt (lift (t • a))
        (ContinuousLinearMap.id ℝ Point + t • fderiv ℝ (vector a) x) x := by
      rw [lift_path]
      exact (hasFDerivAt_id x).add (hd.const_smul t)
    rw [hs.fderiv,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg t)).trans ht.le
  have hl : δ < 1 := by
    change (1:ℝ)/2 < 1
    norm_num
  obtain ⟨e,he',hs⟩ := diffeo_near_id (lift_smooth (t • a)) hl he
  exact Inverse.of_homeomorph he' hs

theorem path_regular (a : Field) : ∀ᶠ t : ℝ in 𝓝 0, Regular (t • a) := by
  filter_upwards [path_diffeo a] with t ht
  obtain ⟨b,hb⟩ := ht
  exact hb.regular

#print axioms derivative_bound
#print axioms path_diffeo
#print axioms path_regular
end Three
end ADM.DiffJet
