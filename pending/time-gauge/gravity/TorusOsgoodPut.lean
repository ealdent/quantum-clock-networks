import TorusOsgoodCanonical
import TorusOsgoodJetComp

/-! # Varying retained coordinates of a larger symbol -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}


/-- Replace precisely the image coordinates. -/
def put (e : ι ↪ κ) (z : κ → ℂ) (x : ι → ℂ) : κ → ℂ := Function.extend e x z

theorem put_image (e : ι ↪ κ) (z : κ → ℂ) (x : ι → ℂ) (i : ι) :
    put e z x (e i) = x i := e.injective.extend_apply x z i

theorem put_outside (e : ι ↪ κ) (z : κ → ℂ) (x : ι → ℂ) {j : κ} (hj : j ∉ range e) :
    put e z x j = z j := Function.extend_apply' _ _ _ hj

theorem put_comp (e : ι ↪ κ) (z : κ → ℂ) (x : ι → ℂ) : (put e z x) ∘ e = x :=
  funext (put_image e z x)

theorem put_self (e : ι ↪ κ) (z : κ → ℂ) : put e z (z ∘ e) = z := by
  funext j
  by_cases hj : j ∈ range e
  · obtain ⟨i,rfl⟩ := hj
    exact put_image e _ _ _
  exact put_outside e _ _ hj

variable [DecidableEq κ] [DecidableEq ι]

theorem put_axis (e : ι ↪ κ) (z : κ → ℂ) (x : ι → ℂ) (i : ι) (c : ℂ) (t : ℝ) :
    put e z (x + t • axis i c) = put e z x + t • axis (e i) c := by
  funext j
  by_cases hj : j ∈ range e
  · obtain ⟨j,rfl⟩ := hj
    by_cases h : j = i
    · subst j
      simp [put_image,axis]
    simp [put_image,axis,h,show e j ≠ e i from fun he => h (e.injective he)]
  have h : j ≠ e i := fun he => hj ⟨i,he.symm⟩
  simp [put_outside e z _ hj,axis,h]

theorem along_put (e : ι ↪ κ) (z : κ → ℂ) (f : CF κ) (i : ι) (c : ℂ) :
    along (axis i c) (f ∘ put e z) = along (axis (e i) c) f ∘ put e z := by
  funext x
  simp only [along,lineDeriv,Function.comp_def,put_axis]

theorem annihilate_put (e : ι ↪ κ) (z : κ → ℂ) (f : CF κ) (i : ι) :
    annihilate i (f ∘ put e z) = annihilate (e i) f ∘ put e z := by
  unfold annihilate partialZ
  rw [along_put,along_put]
  rfl

theorem grad_put (e : ι ↪ κ) (z : κ → ℂ) (F : Symbol2 κ) (i : ι) :
    annihilate i (F.env.val ∘ put e z) = (F.grad (e i)).val ∘ put e z := by
  rw [annihilate_put,funext (F.first _).eq]

theorem hess_put (e : ι ↪ κ) (z : κ → ℂ) (F : Symbol2 κ) (i j : ι) :
    annihilate j (annihilate i (F.env.val ∘ put e z)) =
      (F.hess (e i) (e j)).val ∘ put e z := by
  rw [grad_put,annihilate_put,funext (F.second _ _).eq]

#print axioms grad_put
#print axioms hess_put
end ADM.Quantum.Osgood
