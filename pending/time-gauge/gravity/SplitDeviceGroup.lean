import SplitDeviceBase

/-! # Grouping spectral components by their distinct energies -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A : H →L[ℂ] H}

/-- Sum all continuous components associated with a repeated energy.
The grouped operators work simultaneously for every input. -/
theorem device_of_components {ι : Type} [Fintype ι] (E : ι → ℝ) (P : ι → H →L[ℂ] H)
    (ht : ∀ x, ∑ i, P i x = x) (he : ∀ i x, A (P i x) = (E i:ℂ) • P i x) :
    ∃ D : Device A, D.m ≤ Fintype.card ι ∧ ∀ i, ∃ j, D.E j = E i := by
  classical
  let S := univ.image E
  let G (e : ℝ) := ∑ i with E i = e, P i
  have hsum (x : H) : ∑ e ∈ S, G e x = x := by
    simp only [G,ContinuousLinearMap.sum_apply]
    exact (sum_fiberwise_of_maps_to (s:=univ) (g:=E) (t:=S)
      (fun i hi => mem_image_of_mem _ hi) (fun i => P i x)).trans (ht x)
  have hEig (e : ℝ) (x : H) : A (G e x) = (e:ℂ) • G e x := by
    simp only [G,ContinuousLinearMap.sum_apply,map_sum,Finset.smul_sum]
    apply sum_congr rfl
    intro i hi
    rw [he,(mem_filter.mp hi).2]
  let σ := (Fintype.equivFin S).symm
  let D : Device A :=
    { m := Fintype.card S
      E := fun j => (σ j).val
      P := fun j => G (σ j)
      distinct := Subtype.val_injective.comp σ.injective
      total := fun x => (σ.sum_comp (fun i : S => G i x)).trans
        ((sum_subtype S (fun _ => Iff.rfl) (fun e => G e x)).symm.trans (hsum x))
      eigen := fun _ x => hEig _ x }
  refine ⟨D,?_,fun i => ?_⟩
  · change Fintype.card S ≤ Fintype.card ι
    rw [Fintype.card_coe]
    exact card_image_le.trans_eq card_univ
  let e : S := ⟨E i,mem_image_of_mem _ (mem_univ i)⟩
  exact ⟨σ.symm e,congrArg Subtype.val (σ.apply_symm_apply e)⟩

#print axioms device_of_components
end ADM.Split.Clock
