import Formal.ClockDateTripleRatio
import Formal.ClockDateTripleOpposite

/-!
Cycle three copies of the same system. The permutation preserves every additive total and its inverse is its square.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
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

omit [Fintype Z] in
theorem steady (h : ExchangeRead.Stationary F A) (g : ExchangeRead.Stationary F B)
    (k : ExchangeRead.Stationary F C) :
    ExchangeRead.Stationary (total F) (copies A B C) := by
  intro x y p
  simp only [copies,Matrix.kroneckerMap_apply,mul_ne_zero_iff] at p
  rw [total,total,h _ _ p.1.1,g _ _ p.1.2,k _ _ p.2]

end ClockNetwork.CycleProbe
