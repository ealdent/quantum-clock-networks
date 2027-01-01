import SlicePacketSpace

/-! The translation group is strongly continuous and preserves separability. -/
noncomputable section
namespace ADM.Slice.Packet
open Filter Set WaveSharp
open scoped Topology Real ComplexConjugate InnerProductSpace
open LocalAction.Torus (chord chord_gt_iff chord_symm)
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 920000
variable {R : ℝ} {x y : X}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem U_entry_norm (v : Space E) (k : Mode) (d : X) :
    ‖U E d v k‖ = ‖v k‖ := by
  rw [U_apply,norm_smul,phase_norm,one_mul]

theorem U_continuous (v : Space E) : Continuous (fun d : X => U E d v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let f : Mode → X → ℝ := fun k d => ‖U E d v k - U E x v k‖^2
  have hf (k : Mode) : Continuous (f k) := by
    unfold f
    simp only [U_apply,angle,phase]
    fun_prop
  have hs : Summable (fun k => ‖v k‖^2) := by
    simpa using (lp.memℓp v).summable (by norm_num)
  have hb (k : Mode) (d : X) : ‖f k d‖ ≤ 4 * ‖v k‖^2 := by
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := norm_sub_le (U E d v k) (U E x v k)
    rw [U_entry_norm,U_entry_norm] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by nlinarith)
  have he : (fun d : X => ∑' k, f k d) = (fun d : X => ‖U E d v - U E x v‖^2) := by
    funext d
    change ∑' k, ‖(U E d v - U E x v) k‖^2 = ‖U E d v - U E x v‖^2
    simpa using (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (U E d v - U E x v)).symm
  have hc := continuous_tsum hf (hs.mul_left 4) hb
  rw [he] at hc
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hc.tendsto x).sqrt
  simpa only [sub_self,norm_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (le_refl 0)] using ht

open TopologicalSpace

theorem separable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SeparableSpace E] :
    SeparableSpace (Space E) := by
  let S : Set (Space E) := ⋃ k : Mode, range (lp.single (E:=fun _ : Mode => E) 2 k)
  have hs : IsSeparable S := IsSeparable.iUnion fun k => isSeparable_range
    (lp.isometry_single (E:=fun _ : Mode => E) (p:=2) k).continuous
  have he : closure (↑(Submodule.span ℂ S) : Set (Space E)) = univ := by
    apply eq_univ_of_forall
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (p:=2) (by norm_num) v) ?_
    refine Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ => ?_
    exact Submodule.subset_span (mem_iUnion.mpr ⟨k,v k,rfl⟩)
  have h := (hs.span (R:=ℂ)).closure
  rw [he] at h
  exact isSeparable_univ_iff.mp h

#print axioms U_continuous
#print axioms separable
end ADM.Slice.Packet
