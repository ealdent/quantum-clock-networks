import SliceConeRecoverSix
import SliceLorentzBasis

/-! # Recovering the spatial form from six inverse-metric readings -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Cone
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {f g : Frame} {z : Jet}

private theorem up_induced (hf : z ∈ f.dom) (l : Cov) (x : X) :
    f.up z l = x ↔ l = Lorentz.induced f.g z x := by
  have hs : Lorentz.Spacelike f.g z := f.pos z hf
  have he : Lorentz.up f.g z l = f.up z l :=
    (Lorentz.up_eq hs l _).mpr fun y => (f.raise z hf l y).symm
  rw [← he,Lorentz.up_eq hs]
  exact ⟨fun h => ContinuousLinearMap.ext h,fun h y => DFunLike.congr_fun h y⟩

/-- Equality on the upper triangle recovers the inverse spatial metric,
without assuming that the two normal vectors agree. The diagonal
rays are twice the coordinate covectors. -/
theorem up_of_six (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (h : ∀ i j : Fin 3, i ≤ j → ray i j (f.up z (ray i j)) = ray i j (g.up z (ray i j))) :
    f.up z = g.up z := by
  have hq (i j : Fin 3) : ray i j (f.up z (ray i j)) = ray i j (g.up z (ray i j)) := by
    rcases le_total i j with hij | hji
    · exact h i j hij
    · rw [show ray i j = ray j i by rw [ray,ray,add_comm]]
      exact h j i hji
  have hd (i : Fin 3) : axisCov i (f.up z (axisCov i)) = axisCov i (g.up z (axisCov i)) := by
    have hs := hq i i
    simp only [ray,map_add,ContinuousLinearMap.add_apply] at hs
    linarith only [hs]
  have ha (i : Fin 3) : f.up z (axisCov i) = g.up z (axisCov i) := by
    funext j
    change axisCov j (f.up z (axisCov i)) = axisCov j (g.up z (axisCov i))
    have hs := hq i j
    simp only [ray,map_add,ContinuousLinearMap.add_apply,up_symm hf (axisCov i) (axisCov j),
      up_symm hg (axisCov i) (axisCov j)] at hs
    linarith only [hs,hd i,hd j]
  apply ContinuousLinearMap.ext
  intro l
  funext i
  change axisCov i (f.up z l) = axisCov i (g.up z l)
  rw [up_symm hf,up_symm hg,ha]

/-- These six readings identify exactly the induced spatial metric.
Agreement of the ambient spacetime forms is unnecessary. -/
theorem induced_iff_six (hf : z ∈ f.dom) (hg : z ∈ g.dom) :
    Lorentz.induced f.g z = Lorentz.induced g.g z ↔
    ∀ i j : Fin 3, i ≤ j → ray i j (f.up z (ray i j)) = ray i j (g.up z (ray i j)) := by
  constructor
  · intro he i j _
    have hu (l : Cov) : f.up z l = g.up z l := by
      rw [up_induced hf,he,← up_induced hg]
    rw [hu]
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    rw [← up_induced hg,← up_of_six hf hg h,up_induced hf]

theorem induced_separates {Ω : Type} {F : Ω → Frame} (hz : ∀ ω, z ∈ (F ω).dom)
    (hinj : Function.Injective (fun ω => Lorentz.induced (F ω).g z))
    {ω η : Ω} (hne : ω ≠ η) :
    ∃ i j : Fin 3, i ≤ j ∧
      ray i j ((F ω).up z (ray i j)) ≠ ray i j ((F η).up z (ray i j)) := by
  by_contra! h
  exact hne (hinj ((induced_iff_six (hz ω) (hz η)).mpr h))

#print axioms up_of_six
#print axioms induced_iff_six
#print axioms induced_separates

end ADM.Slice.ContinuousMeter
