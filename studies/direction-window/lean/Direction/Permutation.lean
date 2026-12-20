import Direction.Measurements

-- ClockCycleProbeAction.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

abbrev Three (Z : Type) := (Z × Z) × Z

def copies (A B C : Mat Z) : Mat (Three Z) := (A ⊗ₖ B) ⊗ₖ C

def turn (x : Three Z) : Three Z := ((x.2,x.1.1),x.1.2)

def cycle (Z : Type) : Mat (Three Z) := fun x y => if turn x = y then 1 else 0

def total (F : Z → ℝ) (x : Three Z) := F x.1.1 + F x.1.2 + F x.2

variable {x y : Three Z}

theorem step (M : Mat (Three Z)) (x y : Three Z) :
    (cycle Z * M) x y = M (turn x) y := by
  simp [Matrix.mul_apply,cycle]

theorem twice (x y : Three Z) :
    (cycle Z * cycle Z) x y = if turn (turn x) = y then 1 else 0 := by
  rw [step];rfl

theorem cube (Z : Type) [Fintype Z] : cycle Z * cycle Z * cycle Z = 1 := by
  ext x y
  rw [mul_assoc,step,twice,Matrix.one_apply]
  rfl

theorem adjoint (Z : Type) [Fintype Z] :
    (cycle Z).conjTranspose = cycle Z * cycle Z := by
  ext x y
  have e : turn y = x ↔ turn (turn x) = y :=
    ⟨fun h => by rw [← h];rfl,fun h => by rw [← h];rfl⟩
  rw [Matrix.conjTranspose_apply,twice];simp [cycle,e]

theorem conserved (F : Z → ℝ) : Commute (Epoch.law (total F)) (cycle Z) := by
  apply Epoch.diagonal_law
  intro x y h
  have g : turn x = y := by by_contra e;exact h (by simp [cycle,e])
  rw [← g,total,total,turn];dsimp;ring

theorem product {Y : Type} [Fintype Y] {R : Mat Y} (h : State R) (g : State C) :
    State (R ⊗ₖ C) := by
  constructor
  · obtain ⟨u,e⟩ := ProgramPacking.rays h.positive
    obtain ⟨v,d⟩ := ProgramPacking.rays g.positive
    rw [e,d,MixedReference.tensor_left]
    apply Matrix.nonneg_iff_posSemidef.mp
    refine sum_nonneg fun i _ => ?_
    rw [MixedReference.tensor_right]
    exact sum_nonneg fun j _ => by rw [MixedReference.tensor_ray];exact (ray_psd _).nonneg
  rw [Matrix.trace_kronecker,h.normalized,g.normalized,one_mul]

theorem state (h : State A) (g : State B) (k : State C) :
    State (copies A B C) :=
  product (ExchangeRead.tensor_state h g) k

end ClockNetwork.CycleProbe
end

-- ClockCycleProbeTrace.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def phase (A B C : Mat Z) := (A*B*C).trace

theorem forward (A B C : Mat Z) : (cycle Z * copies A B C).trace = phase A B C := by
  have e : phase A B C = (B*(C*A)).trace := by
    rw [← mul_assoc,Matrix.trace_mul_cycle B C A,phase]
  rw [e]
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,step,copies,turn,
    Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem backward (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian) :
    (cycle Z * cycle Z * copies A B C).trace = conj (phase A B C) := by
  have m : (copies A B C).conjTranspose = copies A B C := by
    rw [copies,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,h.eq,g.eq,k.eq]
  rw [← forward]
  change _ = star (cycle Z * copies A B C).trace
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,m,adjoint,Matrix.trace_mul_comm]

def changeBasis (U A : Mat Z) := U * A * U.conjTranspose

end ClockNetwork.CycleProbe
end

-- ClockCycleProbeSector.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def Root (a : ℂ) := a * conj a = 1 ∧ conj a * conj a = a

def sector (Z : Type) [Fintype Z] (a : ℂ) :=
  (3:ℂ)⁻¹ • ((1 : Mat (Three Z)) + a • cycle Z + conj a • (cycle Z * cycle Z))

theorem symmetric (Z : Type) [Fintype Z] (a : ℂ) : (sector Z a).IsHermitian := by
  have b : (cycle Z*cycle Z).conjTranspose = cycle Z := by
    rw [← adjoint,Matrix.conjTranspose_conjTranspose]
  unfold Matrix.IsHermitian sector
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,b,adjoint]
  simp only [Complex.star_def,map_inv₀,map_ofNat,starRingEnd_self_apply]
  rw [add_right_comm]

theorem eigen (Z : Type) [Fintype Z] (h : Root a) : cycle Z * sector Z a = conj a • sector Z a := by
  rw [sector,Matrix.mul_smul,mul_add,mul_add,mul_one,Matrix.mul_smul,Matrix.mul_smul,
    ← mul_assoc,cube,smul_comm (conj a),smul_add (conj a),smul_add (conj a),
    smul_smul (conj a),smul_smul (conj a),
    h.2,mul_comm (conj a) a,h.1,one_smul]
  module

theorem projects (Z : Type) [Fintype Z] (h : Root a) : sector Z a * sector Z a = sector Z a := by
  conv_lhs => lhs;rw [sector]
  rw [Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc,eigen Z h,Matrix.mul_smul,eigen Z h,smul_smul,smul_smul,h.1,h.2,
    one_smul,smul_smul,h.1,one_smul]
  module

def test (Z : Type) [Fintype Z] (a : ℂ) := op (sector Z a)

theorem projection (h : A.IsHermitian) (p : A*A=A) : Storage.Sharp (op A) := by
  refine ⟨BinarySign.symmetric h,fun v => ?_⟩
  rw [op,← Matrix.toLin'_mul_apply,p]

theorem sharp (Z : Type) [Fintype Z] (h : Root a) : Storage.Sharp (test Z a) :=
  projection (symmetric Z a) (projects Z h)

theorem legal (F : Z → ℝ) (a : ℂ) :
    Commute (Epoch.law (total F)) (mat (test Z a)) := by
  rw [test,BinarySign.matrix,sector]
  have t := conserved F
  exact (((Commute.one_right _).add_right (t.smul_right _)).add_right
    ((t.mul_right t).smul_right _)).smul_right _

end ClockNetwork.CycleProbe
end

-- ClockCycleProbeChance.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def read (a : ℂ) (A B C : Mat Z) :=
  probability (test Z a) (copies A B C)

theorem identity (h : A.IsHermitian) (g : B.IsHermitian) (k : C.IsHermitian) (a : ℂ) :
    (sector Z a * copies A B C).trace =
      ((copies A B C).trace + ↑(2 * (a * phase A B C).re)) / (3:ℂ) := by
  rw [sector,Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,forward,backward h g k,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    ← map_mul,add_assoc,Complex.add_conj,div_eq_mul_inv,mul_comm]

theorem chance (h : State A) (g : State B) (k : State C) (a : ℂ) :
    read a A B C = (1 + 2 * (a * phase A B C).re)/3 := by
  change (mat (op (sector Z a)) * copies A B C).trace.re = _
  rw [BinarySign.matrix,
    identity h.positive.isHermitian g.positive.isHermitian k.positive.isHermitian,
    (state h g k).normalized]
  norm_num [Complex.div_re]

end ClockNetwork.CycleProbe
end

-- ClockCycleProbeRoot.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def omega : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

theorem plain : Root 1 := by simp [Root]

theorem primitive : Root omega := by
  have p := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> apply Complex.ext <;>
    simp only [omega,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.one_re,Complex.one_im] <;> nlinarith

theorem other : Root (conj omega) := by
  refine ⟨by rw [starRingEnd_self_apply,mul_comm,primitive.1],?_⟩
  simpa only [map_mul,starRingEnd_self_apply] using congrArg (conj : ℂ → ℂ) primitive.2

end ClockNetwork.CycleProbe
end
