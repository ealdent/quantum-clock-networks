import Formal.ClockPortAverageCounts

/-!
Pass from collective unitaries to tensor powers of arbitrary linear maps. Equal Gram matrices of the columns extend the polar factor to a unitary even for singular maps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}

open scoped ComplexOrder MatrixOrder

theorem same_product (h : Fixed (group X I) R) (f : X → ℂ) :
    Commute (power I (diag f)) R := by
  rw [diagonal]
  change _ * _ = _ * _
  ext u v
  rw [diag,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : R u v = 0
  · rw [e,mul_zero,zero_mul]
  have p : tensor (fun _ : I => f) u = tensor (fun _ : I => f) v := by
    change (∏ i, f (u i)) = ∏ i, f (v i)
    rw [grouped,grouped]
    exact prod_congr rfl fun a _ => by rw [counts h e a]
  rw [p,mul_comm]

theorem hermitian (h : Fixed (group X I) R) (u : A.IsHermitian) :
    Commute (power I A) R := by
  obtain ⟨V,f,k,y⟩ := UnitaryClock.diagonalize u
  have a : V * Vᴴ = 1 := Matrix.mul_eq_one_comm.mp k
  have v : A = V * diag (fun i => (f i : ℂ)) * Vᴴ := by
    rw [diag,← y,UnitaryClock.basis,← Matrix.mul_assoc,← Matrix.mul_assoc,
      a,Matrix.one_mul,Matrix.mul_assoc,a,Matrix.mul_one]
  rw [v,mult,mult]
  exact ((h _ ⟨_,k,rfl⟩).mul_left (same_product h _)).mul_left (h _ ⟨_,CycleMaximum.dual k,rfl⟩)

theorem polar (A : Mat X) : ∃ U P, BasisChange U ∧ P.IsHermitian ∧ A=U*P := by
  let P := CFC.sqrt (Aᴴ*A)
  have p : P.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have g : Pᴴ * P = Aᴴ*A := by
    rw [p.eq]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have r : ∀ i j, dot (fun k => P k i) (fun k => P k j) =
      dot (fun k => A k i) (fun k => A k j) := fun i j => congrArg (fun M => M i j) g
  obtain ⟨U,u,e⟩ := RayFrame.gram.mpr r
  exact ⟨U,P,u,p,Matrix.ext fun i j => (congrFun (e j) i).symm⟩

theorem linear (h : Fixed (group X I) R) (A : Mat X) : Commute (power I A) R := by
  obtain ⟨U,P,u,p,rfl⟩ := polar A
  rw [mult]
  exact (h _ ⟨_,u,rfl⟩).mul_left (hermitian h p)

end ClockNetwork.PortAverage
