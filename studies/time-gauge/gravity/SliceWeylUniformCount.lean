import SliceWeylLineCost
import SliceWeylEscape

/-! # Finite-window dimension bound for any neutral encoding -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open WaveSharp (Momentum)
open Quantum.AntiWick (basis basis_left)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

private theorem weight_mono {a b : ℝ} (h : a ≤ b) (x : Space) :
    Low.weight a x ≤ Low.weight b x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun μ _ _ => sq_nonneg _)
  intro μ hm
  obtain ⟨hz,ht⟩ := (Low.finite a).mem_toFinset.mp hm
  exact (Low.finite b).mem_toFinset.mpr ⟨hz,ht.trans h⟩

/-- Any finite orthonormal family in the physical sector can spend at most one
unit of total squared weight per neutral output occupation. -/
theorem capacity {ι : Type} [Fintype ι] {v : ι → Space} (hv : Orthonormal ℂ v)
    (hn : ∀ i, toAmbient (v i) ∈ neutral) (A : ℝ) :
    ∑ i, Low.weight A (v i) ≤
      ((((Low.finite A).toFinset).filter (fun μ => charge μ = 0)).card : ℝ) := by
  classical
  have ho : Orthonormal ℂ (fun i => incl (v i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [incl.inner_map_map,orthonormal_iff_ite.mp hv]
  let S := ((Low.finite A).toFinset).filter (fun μ => charge μ = 0)
  have he (i : ι) : Low.weight A (v i) = ∑ μ ∈ S, ‖incl (v i) μ‖^2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro μ hm hμ
    have hz : incl (v i) μ = 0 := by
      by_contra h
      exact hμ (Finset.mem_filter.mpr ⟨hm,(Escape.support (hn i) h).2⟩)
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _μ ∈ S, (1:ℝ) := by
      refine Finset.sum_le_sum fun μ _ => ?_
      have h := ho.sum_inner_products_le (s:=Finset.univ) (basis Momentum μ)
      rw [(basis Momentum).orthonormal.norm_eq_one,one_pow] at h
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
        rw [norm_inner_symm, basis_left])) h
    _ = _ := by simp [S]

/-- A fixed lower bound on the weight of every image in its shifted window
forces the neutral count in the enlarged output window to dominate the input count. -/
theorem count (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    (B M d : ℝ)
    (hw : ∀ μ (hm : ¬HasZero μ), d ≤ Low.weight (total μ + M) (J (Line.atom μ hm))) :
    d * (((Low.finite B).toFinset).card : ℝ) ≤
      ((((Low.finite (B+M)).toFinset).filter (fun μ => charge μ = 0)).card : ℝ) := by
  let S := (Low.finite B).toFinset
  have hm (μ : ↥S) : ¬HasZero μ.val ∧ total μ.val ≤ B :=
    (Low.finite B).mem_toFinset.mp μ.property
  let v (μ : ↥S) := J (Line.atom μ.val (hm μ).1)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro μ ν
    simp only [v,J.inner_map_map,Line.atom_inner,Subtype.val_inj]
  refine le_trans ?_ (capacity ho (fun μ => hn _) (B+M))
  calc
    _ = ∑ _μ : ↥S, d := by simp [S,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun μ _ =>
      (hw μ.val (hm μ).1).trans (weight_mono (add_le_add_right (hm μ).2 M) _)

#print axioms capacity
#print axioms count
end ADM.Slice.Tidal.Fock.Thermal
