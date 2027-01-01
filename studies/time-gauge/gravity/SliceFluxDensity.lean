import SliceFluxDensitySlot

/-! # Push both fixed-frame sets of detector components as scalar densities -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

/-- The two tensor indices here name components in a fixed frame. The spatial
label measure changes, while the frame itself is not dragged by the mark map. -/
def pushDensity (V : Vec R) (F : Data) (s : ℝ) : Data :=
  (fun j k => pushSlot V (F.1 j k) s, fun j k => pushSlot V (F.2 j k) s)

theorem pushDensity_zero (V : Vec R) (F : Data) : pushDensity V F 0 = F := by
  apply Prod.ext <;> funext j k <;> exact pushSlot_zero _ _

theorem pushDensity_smooth (V : Vec R) (F : Data) : Smooth (pushDensity V F) :=
  ⟨fun _ _ => pushSlot_regular _ _,fun _ _ => pushSlot_regular _ _⟩

theorem pushDensity_jet (V : Vec R) (F : Data) :
    (∀ j k, JetVariation (fun s => (pushDensity V F s).1 j k) ((drag V F).1 j k)) ∧
    (∀ j k, JetVariation (fun s => (pushDensity V F s).2 j k) ((drag V F).2 j k)) := by
  rw [drag,Fin.sum_univ_three]
  constructor
  · intro j k
    have h := pushSlot_jet V (F.1 j k)
    rw [Fin.sum_univ_three] at h
    exact h
  intro j k
  have h := pushSlot_jet V (F.2 j k)
  rw [Fin.sum_univ_three] at h
  exact h

theorem pushDensity_exact (V : Vec R) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (x : Point) (F : Data) (j k : I),
      eval (mark (s • V) x) ((pushDensity V F s).1 j k) *
        LinearMap.det (fderiv ℝ (mark (s • V)) x).toLinearMap = eval x (F.1 j k) ∧
      eval (mark (s • V) x) ((pushDensity V F s).2 j k) *
        LinearMap.det (fderiv ℝ (mark (s • V)) x).toLinearMap = eval x (F.2 j k) := by
  filter_upwards [pushSlot_exact V] with s hs
  intro x F j k
  have h := (hs x).2.2.2.2
  exact ⟨h _,h _⟩

#print axioms pushDensity_zero
#print axioms pushDensity_smooth
#print axioms pushDensity_jet
#print axioms pushDensity_exact
end ADM.Slice.GraphFlux.ProperNormal
