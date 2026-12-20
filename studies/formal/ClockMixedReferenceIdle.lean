import Formal.ClockMixedReferenceDevice

/-!
Tensor the reference law with an idle register. Copy each spectral
projector into all blocks without subdividing a degenerate energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

def idle (J : Type) (K : Operator Y) := byLabel (Equiv.refl (J × Y)) (fun _ => K)

omit [Fintype Y] [Fintype J] in
theorem idle_at (u : J × Y → ℂ) (j : J) (y : Y) :
    idle J K u (j,y) = K (fun z => u (j,z)) y := rfl

theorem idle_sym (J : Type) [Fintype J] (s : SymmetricOp K) : SymmetricOp (idle J K) :=
  byLabel_herm _ _ (fun _ => s)

def idle_bands (J : Type) [Fintype J] (B : Bands K E) : Bands (idle J K) E where
  part i := idle J (B.part i)
  herm i := idle_sym J (B.herm i)
  distinct := B.distinct
  total u := by
    funext ⟨j,y⟩
    simp only [sum_apply,idle_at]
    exact (sum_apply _ _ _).symm.trans (congrFun (B.total (fun z => u (j,z))) y)
  value i u := by
    funext ⟨j,y⟩
    exact congrFun (B.value i (fun z => u (j,z))) y
  keeps i u h := by
    funext ⟨j,y⟩
    exact congrFun (B.keeps i (fun z => u (j,z)) (funext fun z => congrFun h (j,z))) y

omit [Fintype X] [Fintype Y] in
theorem idle_rule {T : Operator (X × Y)} (h : Commute (joined H K) T) (J : Type) :
    Commute (joined H (idle J K)) (byLabel (shuffle J X Y) (fun _ => T)) := by
  apply LinearMap.ext
  intro u
  funext ⟨x,j,y⟩
  exact congrFun (commute_apply _ _ h (Apparatus.slice (shuffle J X Y) u j)) (x,y)

end ClockNetwork.MixedReference
