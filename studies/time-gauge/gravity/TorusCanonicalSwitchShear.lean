import TorusCanonicalSwitchClock
import TorusGravitonCentralBuilt
/-! # The high-frequency meter is insensitive to the shear occupation of the pivot -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open AntiWick.Infinite.Quadrature.Scale (atom)
open AntiWick.Infinite (AllMode ket)
open Fluct (shearMatrixUnit)

theorem shear_supported (g : Fin 5) (n m : ℕ) :
    Pair.Central.Supported ∅ (shearMatrixUnit g n m) := by
  intro i _ k l
  have hl : Pair.left i ≠ .inl g := by simp [Pair.left]
  have hr : Pair.right i ≠ .inl g := by simp [Pair.right]
  have hh : Commute (Pair.E i k l) (Fluct.E (.inl g) n m) :=
    (Pair.slots_commute hl k l n m).mul_left (Pair.slots_commute hr k l n m)
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun A : AntiWick.Infinite.Space →L[ℂ] AntiWick.Infinite.Space =>
    A x.val) hh.eq

theorem shear_vacuum (g : Fin 5) (n : ℕ) : shearMatrixUnit g n 0 vacuum = atom g n := by
  let r : Fluct.Rest (.inl g) := ⟨0,by simp⟩
  have hv : vacuum.val = AntiWick.basis AllMode (Fluct.seat (.inl g) 0 r) := by
    simp only [vacuum,ket,Fluct.seat,r,Multiset.replicate_zero,zero_add]
  apply Subtype.ext
  rw [Fluct.shearMatrixUnit_apply,hv,Fluct.E_basis,if_pos rfl]
  simp only [Fluct.seat,r,add_zero]
  rfl

theorem shear_zero (g : Fin 5) (n k : ℕ) :
    ‖Pair.reader k (atom g n)‖ ≤ ‖Pair.reader k vacuum‖ := by
  have hh := Pair.Central.reader_commute (n:=k) (shear_supported g n 0)
    (Finset.disjoint_empty_right _)
  rw [← shear_vacuum,← ContinuousLinearMap.mul_apply,hh.eq,ContinuousLinearMap.mul_apply]
  exact ((shearMatrixUnit g n 0).le_of_opNorm_le (Fluct.shearMatrixUnit_norm _ _ _) _).trans_eq
    (one_mul _)

theorem pivot_meter (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :
    ‖Pair.timeMeter h (pivot β ρ w h)‖ ≤ ‖Pair.timeMeter h vacuum‖ :=
  shear_zero 0 (index β ρ w h) (Pair.level h)

#print axioms shear_supported
#print axioms shear_vacuum
#print axioms shear_zero
#print axioms pivot_meter

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
