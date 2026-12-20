import Formal.ClockLotFrameOrbit

/-!
A common convex mixture stays in the same set under every subsequent frame change. Every strict linear inequality valid on the entire orbit persists throughout its closed convex hull.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindFrame (repeatOn)
open BlindStep (Pattern width)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → Pattern}
variable {U V W : Mat Lab} {p t a : ℝ} {d : I → ℝ}
variable {A B : Bank L}

local instance (priority := 2100) : DecidableEq Lab := fun x y => Classical.propDecidable (x=y)
local instance (priority := 2600) : DecidableEq (I → Lab) := fun x y => Classical.propDecidable (x=y)

omit [Fintype J] in
theorem self (L : J → Pattern) (A : Bank L) : A ∈ hull L A := by
  refine subset_closure (subset_convexHull ℝ _ ⟨1,⟨UnitaryAverage.identity _,
    Commute.one_right _⟩,?_⟩)
  funext j
  change changeBasis _ _ = _
  rw [BlindFrame.identity,changeBasis,Matrix.conjTranspose_one,one_mul,mul_one]

omit [Fintype J] in
theorem product (L : J → Pattern) (A : Bank L) (U V : Mat Lab) :
    act L U (act L V A) = act L (U*V) A := by
  funext j
  change changeBasis _ (changeBasis _ _) = changeBasis _ _
  rw [← OddFlip.compose,BlindFrame.mul]

theorem stays (g : Allowed (total clock) W) (m : B ∈ hull L A) :
    act L W B ∈ hull L A := by
  have c := (act L W).continuous_of_finiteDimensional
  have h : (act L W) '' orbit L A ⊆ orbit L A := by
    rintro _ ⟨_,⟨V,v,rfl⟩,rfl⟩
    exact ⟨W*V,OddFlip.together g v,(product L A _ _).symm⟩
  apply closure_mono (convexHull_mono h)
  rw [← LinearMap.image_convexHull]
  exact image_closure_subset_closure_image c ⟨_,m,rfl⟩

theorem keeps (m : B ∈ hull L A) (r : Bank L →ₗ[ℝ] ℝ)
    (h : ∀ W, Allowed (total clock) W → 0 < r (act L W A)) : 0 < r B := by
  have c := r.continuous_of_finiteDimensional
  obtain ⟨W,w,a⟩ := (OddFlip.compact clock).exists_isMinOn
    ⟨1,⟨UnitaryAverage.identity _,Commute.one_right _⟩⟩ (c.comp (continuous L A)).continuousOn
  apply (h W w).trans_le
  let S := {D : Bank L | r (act L W A) ≤ r D}
  have u : IsClosed S := isClosed_le continuous_const c
  apply closure_minimal _ u m
  apply convexHull_min
  · rintro _ ⟨V,v,rfl⟩
    exact a v
  intro D d E e x y g k b
  change r (act L W A) ≤ r _ at d e ⊢
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have p := add_le_add (mul_le_mul_of_nonneg_left d g) (mul_le_mul_of_nonneg_left e k)
  rwa [← add_mul,b,one_mul] at p

end ClockNetwork.LotFrame
