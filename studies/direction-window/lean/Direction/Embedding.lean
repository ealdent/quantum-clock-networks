import Direction.ThreePorts

-- ClockFrameShellEncode.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def Iso (V : Matrix Y X ℂ) := V.conjTranspose * V = 1
def send (V : Matrix Y X ℂ) (A : Mat X) := V * A * V.conjTranspose
def pull (V : Matrix Y X ℂ) (T : Operator Y) := op (V.conjTranspose * mat T * V)

theorem product (p : Iso V) (A B : Mat X) : send V A * send V B = send V (A*B) := by
  have v (D : Matrix X Y ℂ) : V.conjTranspose * (V*D) = D := by
    rw [← Matrix.mul_assoc,show V.conjTranspose * V = 1 from p,Matrix.one_mul]
  simp only [send,Matrix.mul_assoc,v]

theorem trace (p : Iso V) (A : Mat X) : (send V A).trace = A.trace := by
  rw [send,Matrix.trace_mul_cycle,show V.conjTranspose*V=1 from p,one_mul]

theorem state (p : Iso V) (h : State A) : State (send V A) :=
  ⟨h.positive.mul_mul_conjTranspose_same V,(trace p _).trans h.normalized⟩

theorem weight_eq (p : Iso V) (x : X → ℂ) :
    weight (Matrix.toLin' V x) = weight x := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self]
  change star (V.mulVec x) ⬝ᵥ (V.mulVec x) = star x ⬝ᵥ x
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show V.conjTranspose*V=1 from p,Matrix.one_mulVec]

theorem valid (p : Iso V) (g : Effect T) : Effect (pull V T) := by
  have e : pull V T = pullback (Matrix.toLin' V) T := by
    apply LinearMap.ext
    intro x
    apply Apparatus.equal
    intro y
    rw [pull_form]
    apply congrArg Complex.re
    change star y ⬝ᵥ ((V.conjTranspose * mat T * V).mulVec x) =
      star (V.mulVec y) ⬝ᵥ T (V.mulVec x)
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,mat,LinearMap.toMatrix'_mulVec]
  rw [e]
  exact pulled_effect _ _ (weight_eq p) g

theorem probability_eq (V : Matrix Y X ℂ) (T : Operator Y) (A : Mat X) :
    probability T (send V A) = probability (pull V T) A := by
  change (mat T * (V * A * V.conjTranspose)).trace.re =
    (mat (op (V.conjTranspose * mat T * V)) * A).trace.re
  rw [BinarySign.matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc V.conjTranspose (mat T)]

end ClockNetwork.FrameShell
end

-- ClockFrameShellLift.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def meter (V : Matrix Y X ℂ) (M : Operator X) := op (send V (mat M))

theorem lifted (V : Matrix Y X ℂ) (M : Operator X) :
    meter V M = Stationary.lift (Matrix.toLin' V) M := by
  have b : back (Matrix.toLin' V) = Matrix.toLin' V.conjTranspose := by
    apply LinearMap.ext
    intro u
    apply Apparatus.equal
    intro v
    rw [Offset.pairing]
    apply congrArg Complex.re
    change star (V.mulVec v) ⬝ᵥ u = star v ⬝ᵥ V.conjTranspose.mulVec u
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]
  rw [Stationary.lift,b]
  apply LinearMap.ext
  intro x
  rw [meter,op,send,Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply,mat,
    Matrix.toLin'_toMatrix',LinearMap.comp_apply,LinearMap.comp_apply]

theorem sharp (p : Iso V) {M : Operator X} (g : Storage.Sharp M) :
    Storage.Sharp (meter V M) := by
  rw [lifted]
  refine ⟨(Stationary.lifted_effect _ (weight_eq p) (Storage.yes_effect g)).herm,?_⟩
  intro u
  simp only [Stationary.lift,LinearMap.comp_apply,Stationary.decode _ (weight_eq p),g.twice]

theorem correct (p : Iso V) (M : Operator X) (A : Mat X) :
    probability (meter V M) (send V A) = probability M A := by
  change (mat (op (send V (mat M))) * send V A).trace.re = (mat M * A).trace.re
  rw [BinarySign.matrix,product p,trace p]

def Shell (V : Matrix Y X ℂ) (E : Y → ℝ) (r : ℝ) :=
  ∀ y x, V y x ≠ 0 → E y = r

omit [Fintype Y] in
theorem confined {E : Y → ℝ} {r : ℝ} (h : Shell V E r) (A : Mat X) :
    ExchangeRead.Stationary E (send V A) := by
  intro u v t
  by_contra e
  apply t
  simp only [send,Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases a : V u j = 0
  · simp [a]
  have b : V v i = 0 := Classical.byContradiction fun g => e ((h u j a).trans (h v i g).symm)
  simp [b]

end ClockNetwork.FrameShell
end

-- ClockFrameShellTensor.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def triple (V : Matrix Y X ℂ) := (V ⊗ₖ V) ⊗ₖ V

theorem tensor (p : Iso V) (q : Iso W) : Iso (V ⊗ₖ W) := by
  unfold Iso at *
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,p,q]
  exact (UnitaryAverage.both X Z).symm

theorem isometry (p : Iso V) : Iso (triple V) := tensor (tensor p p) p

omit [Fintype Y] [Fintype K] in
theorem separate (V : Matrix Y X ℂ) (W : Matrix K Z ℂ) (A : Mat X) (D : Mat Z) :
    send (V ⊗ₖ W) (A ⊗ₖ D) = send V A ⊗ₖ send W D := by
  simp only [send,Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

omit [Fintype Y] in
theorem three (V : Matrix Y X ℂ) (A B C : Mat X) :
    send (triple V) (CycleProbe.copies A B C) = CycleProbe.copies (send V A) (send V B) (send V C) := by
  rw [triple,CycleProbe.copies,CycleProbe.copies,separate,separate]

end ClockNetwork.FrameShell
end

-- ClockFrameShellFrame.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def extension (V : Matrix Y X ℂ) (U : Mat X) :=
  1 - send V 1 + send V U

omit [Fintype Y] in
theorem adjoint (V : Matrix Y X ℂ) (U : Mat X) :
    (send V U).conjTranspose = send V U.conjTranspose := by
  rw [send,send,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem extended (p : Iso V) (u : BasisChange U) : BasisChange (extension V U) := by
  rw [BasisChange,extension,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,adjoint,adjoint,Matrix.conjTranspose_one]
  simp only [add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,product p,
    show U.conjTranspose * U = 1 from u]
  abel

theorem on_image (p : Iso V) (A U : Mat X) :
    changeBasis (extension V U) (send V A) = send V (changeBasis U A) := by
  rw [changeBasis,changeBasis,extension,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,adjoint,adjoint,Matrix.conjTranspose_one]
  rw [add_mul,sub_mul,one_mul,product p,one_mul,sub_self,zero_add,product p,mul_add,
    mul_sub,mul_one,product p,mul_one,sub_self,zero_add,product p]

theorem law {E : Y → ℝ} {r : ℝ} (g : Shell V E r) (U : Mat X) :
    Commute (Epoch.law E) (extension V U) :=
  ((Commute.one_right _).sub_right (Epoch.diagonal_law (confined g 1))).add_right
    (Epoch.diagonal_law (confined g U))

theorem valid_frame (u : BasisChange U) (p : State A) : State (changeBasis U A) :=
  state (V:=U) u p

end ClockNetwork.FrameShell
end

-- ClockFrameShellLocal.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def keepLeft (M : Mat (X × Y)) : Mat X := fun i j => ∑ y, M (i,y) (j,y)
def keepRight (M : Mat (X × Y)) : Mat Y := fun i j => ∑ x, M (x,i) (x,j)

theorem marginals {M : Mat (X × Y)} {G : Y → ℝ}
    (p : ExchangeRead.Stationary (fun z => F z.1 + G z.2) M) (t : ℝ) :
    let N := shifted (fun z : X × Y => F z.1) M t
    keepLeft N = keepLeft M ∧ keepRight N = keepRight M := by
  constructor
  · ext i j
    apply sum_congr rfl
    intro y _
    by_cases h : M (i,y) (j,y) = 0
    · simp [ExchangeRead.entry,h]
    have e : F i = F j := add_right_cancel (p _ _ h)
    simp [ExchangeRead.entry,ExchangeRead.angle,e,ToneRead.spin,rotation]
  ext i j
  apply sum_congr rfl
  intro x _
  simp [ExchangeRead.entry,ExchangeRead.angle,ToneRead.spin,rotation]

end ClockNetwork.FrameShell
end
