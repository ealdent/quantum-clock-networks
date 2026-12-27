import Formal.ClockFreeClockBlocks

/-!
Even when path products disagree, evaluation at one vertex injects the zero-energy space into the memory. Full dimension means every local input can extend.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} [Fintype X] {M : E → Mat X} {T : V → Mat X}
variable {G : V → E → V → Prop}
open WalkClock

open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {ψ : V × X → ℂ}

abbrev space (G : V → E → V → Prop) (M : E → Mat X) :=
  LinearMap.ker (H G M).mulVecLin

def size (G : V → E → V → Prop) (M : E → Mat X) :=
  Module.finrank ℂ (space G M)

def evaluate (G : V → E → V → Prop) (M : E → Mat X) (r : V) :
    space G M →ₗ[ℂ] (X → ℂ) where
  toFun ψ := atV ψ.val r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inject (c : Connected G r) : Function.Injective (evaluate G M r) := by
  intro ψ φ h
  change atV ψ.val r = atV φ.val r at h
  apply Subtype.ext
  funext ⟨x,i⟩
  change atV ψ.val x i = atV φ.val x i
  obtain ⟨u,a⟩ := c x
  rw [propagate (ψ:=ψ.val) (M:=M) ψ.property a,propagate (ψ:=φ.val) (M:=M) φ.property a,h]

theorem bound (c : Connected G r) : size G M ≤ Fintype.card X := by
  rw [← Module.finrank_pi ℂ]
  exact LinearMap.finrank_le_finrank_of_injective (inject c)

theorem full (c : Connected G r) :
    size G M = Fintype.card X ↔ Function.Surjective (evaluate G M r) := by
  rw [size,← Module.finrank_pi ℂ]
  constructor
  · intro h
    apply LinearMap.range_eq_top.mp
    exact Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj (inject c)).trans h)
  intro h
  exact (LinearEquiv.ofBijective (evaluate G M r) ⟨inject c,h⟩).finrank_eq

theorem maximum (c : Connected G r) :
    size G M = Fintype.card X ↔ ∀ z, Fits G r (fun i w => M i *ᵥ w) z := by
  rw [full c]
  constructor
  · intro h z
    obtain ⟨ψ,e⟩ := h z
    exact ⟨atV ψ.val,e,kernel.mp ψ.property⟩
  intro h z
  obtain ⟨s,e,f⟩ := h z
  exact ⟨⟨fun p => s p.1 p.2,kernel.mpr f⟩,e⟩

end ClockNetwork.FreeClock
