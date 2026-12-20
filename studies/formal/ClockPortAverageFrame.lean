import Formal.ClockPortAveragePowers

/-!
Compact common-frame averaging yields a fixed Hermitian state difference. A Helstrom test of this difference bounds any guaranteed advantage.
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

open scoped Matrix.Norms.Frobenius
def group (X I : Type) [Fintype X] [Fintype I] : Set (Mat (I → X)) :=
  power I '' {U : Mat X | BasisChange U}

theorem unitary (I : Type) [Fintype I] (u : BasisChange U) :
    BasisChange (power I U) := by
  rw [UnitaryAverage.BasisChange,← PortAverage.adjoint,← mult,show Uᴴ*U=1 from u,identity]

theorem actions (X I : Type) [Fintype X] [Fintype I] : Actions (group X I) := by
  refine ⟨⟨1,UnitaryAverage.identity _,identity ..⟩,?_,?_⟩
  · rintro _ ⟨A,a,rfl⟩ _ ⟨B,b,rfl⟩
    exact ⟨_,UnitaryAverage.compose a b,mult ..⟩
  rintro _ ⟨U,p,rfl⟩
  exact unitary _ p

theorem compact (X I : Type) [Fintype X] [Fintype I] : IsCompact (group X I) :=
  (UnitaryAverage.bases X).image (continuous_matrix fun x y =>
    continuous_finset_prod _ fun i _ => continuous_id.matrix_elem (x i) (y i))

def contrast (F G : I → X → ℂ) := ray (tensor F) - ray (tensor G)

theorem expression (T : Operator (I → X)) (F G : I → X → ℂ) (U : Mat X) :
    RayFrame.chance T F G U =
      (1 + probability T (changeBasis (power I U) (contrast F G)))/2 := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,
    contrast,changeBasis,mul_sub,sub_mul,← changeBasis,← changeBasis,
    RayFrame.send,RayFrame.send,apply,apply]
  unfold probability
  rw [mul_sub,Matrix.trace_sub,Complex.sub_re]
  ring

theorem bound (F G : I → X → ℂ) (T : Operator (I → X)) (h : Effect T) :
    ∃ (D : Mat (I → X)) (p : D.IsHermitian), Fixed (group X I) D ∧
      ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ RayFrame.chance (BinarySign.choice p) F G 1 := by
  have a := actions X I
  obtain ⟨D,m,r⟩ := UnitaryAverage.exists_fixed a (contrast F G)
  have p := ParityRead.hermitian ((ray_psd (tensor F)).1.sub (ray_psd (tensor G)).1) m
  have k : Fixed (group X I) (mat (BinarySign.choice p)) :=
    fun _ y => BinarySign.commutes_matrix p (r _ y)
  obtain ⟨_,⟨U,u,rfl⟩,s⟩ := UnitaryAverage.actual m (compact X I) a T
  have y := (BinarySign.optimal p).2
  have v := s.trans ((y.2 _ h).trans_eq y.1.symm)
  unfold probability at v
  unfold BinarySign.mat at k
  rw [UnitaryAverage.pairing k a m] at v
  refine ⟨D,p,r,U,u,?_⟩
  rw [expression,expression,identity,show changeBasis (1 : Mat (I → X)) (contrast F G) =
      contrast F G by simp [changeBasis]]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl v) (by norm_num)

end ClockNetwork.PortAverage
