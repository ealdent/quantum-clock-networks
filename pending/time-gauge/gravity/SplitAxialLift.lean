import SplitAxialVacuum

/-! # Exact smooth vacuum extensions of the axial momentum sector -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial)
open Laplace (normalEdge)
open NodeShift (spatial DS)
variable {n : ℕ} {p t : ℝ} {a b v : Cell n → ℝ}

def axisPoint (x : Point) : Point := x 0 • axis 0

def cylinder (f : R) : R :=
  ⟨fun x => eval (axisPoint x) f,
   (TorusSpace.smooth f).comp ((contDiff_apply ℝ ℝ 0).smul contDiff_const), by
    intro i x
    change eval (axisPoint (x + (2 * Real.pi) • axis i)) f = eval (axisPoint x) f
    by_cases hi : i = 0
    · subst i
      rw [show axisPoint (x + (2 * Real.pi) • axis 0) =
          axisPoint x + (2 * Real.pi) • axis 0 by
        simp [axisPoint,axis,add_smul]]
      exact TorusSpace.periodic f 0 _
    rw [show axisPoint (x + (2 * Real.pi) • axis i) = axisPoint x by simp [axisPoint,axis,hi]]⟩

theorem cylinder_longitudinal (f : R) : Longitudinal (cylinder f) := by
  intro x y h
  change eval (x 0 • axis 0) f = eval (y 0 • axis 0) f
  rw [h]

def extend (a : Cell n → ℝ) : R := cylinder (NodeJet.scalar a 0)

theorem sample_extend (ha : Axial a) : sample n (extend a) = a := by
  funext x
  let y : Cell n := fun i => if i = 0 then x 0 else 0
  have hxy : axisPoint (node n x) = node n y := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [y,axisPoint,axis,node,offset,lift]
    simp [axisPoint,node,offset,lift,y,axis,hi,Ne.symm hi]
  change eval (axisPoint (node n x)) (NodeJet.scalar a 0) = a x
  rw [hxy]
  change sample n (NodeJet.scalar a 0) y = a x
  rw [NodeJet.scalar_value]
  exact ha y x (by simp [y])

/-- Every finite axial profile pair is the exact restriction of smooth
vacuum initial data. One pair of smooth functions works for the whole ray. -/
theorem lift_vacuum (hp : p ≠ 0) (ha : Axial a) (hb : Axial b) :
    ∃ u w : R, Longitudinal u ∧ Longitudinal w ∧ ∀ t : ℝ,
      restrict n (smooth p u w t) = data p a b t ∧
      (∀ f, Torus.flat.H (state (smooth p u w t)) (minimal 0) Torus.cell f = 0) ∧
      (∀ X, Torus.flat.D (state (smooth p u w t)) Torus.cell X = 0) := by
  have h₁ : Longitudinal (extend a) := cylinder_longitudinal _
  have h₂ : Longitudinal (extend b) := cylinder_longitudinal _
  refine ⟨_,_,h₁,h₂,fun t => ⟨?_,full_vacuum hp h₁ h₂ t⟩⟩
  rw [restrict_smooth,sample_extend ha,sample_extend hb]

#print axioms cylinder_longitudinal
#print axioms sample_extend
#print axioms lift_vacuum

end ADM.Split.AxialData
