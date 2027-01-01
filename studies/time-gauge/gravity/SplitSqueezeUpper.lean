import SplitSqueezeSharp

/-! # Matching the physical generator bound at the balanced squeeze -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The bound is matched, up to grid-independent constants, in this regime. -/
theorem generator_upper : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (η : ℝ), 0 < η →
    η * ((n+1:ℕ):ℝ)^2 ≤ 1 →
    ‖generator n (width n η) ((n+1:ℕ):ℝ) 0‖ ≤ B * rate n := by
  obtain ⟨K,V,H⟩ := bounds
  refine ⟨1 + |K| + |V|, by positivity,?_⟩
  intro n η hη h
  obtain ⟨hh,hc,hd⟩ := choose_width n hη.le
  obtain ⟨hk,hv⟩ := H n (width n η) ((n+1:ℕ):ℝ) (hd.trans_le h)
  rw [(optimal _ _).1, hc] at hk
  rw [hc] at hv
  rw [generator,hh,zero_smul,sub_zero,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hη,inv_mul_le_iff₀ hη,split,map_add]
  refine (norm_add_le _ _).trans ((add_le_add hk hv).trans ?_)
  have h0 : 0 ≤ rate n := by unfold rate count; positivity
  calc
    _ = (K + V) * (η * rate n) := by ring
    _ ≤ (1 + |K| + |V|) * (η * rate n) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K,le_abs_self V]) (by positivity)
    _ = _ := by ring

#print axioms generator_upper

end ADM.Split.Squeeze
