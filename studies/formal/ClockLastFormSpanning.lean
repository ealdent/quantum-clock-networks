import Formal.ClockLastFormBasis

/-!
The d initial vectors span the model when b is positive. One more date then certifies the step on the entire space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

omit [Fintype X] in
theorem ket_ext {A B : Matrix X Y ℂ} (h : ∀ i, A *ᵥ ket i = B *ᵥ ket i) : A = B := by
  ext i j
  simpa [Matrix.mulVec,dotProduct,ket] using congrFun (h j) i

omit [Fintype X] in
theorem spanning {A B : Matrix X (Space n) ℂ} (p : 0 < b)
    (h : ∀ i, i ≤ n+1 → A *ᵥ orbit n a b z i = B *ᵥ orbit n a b z i) : A=B := by
  have r (i : Fin (n+1)) : A *ᵥ ket (some i) = B *ᵥ ket (some i) := by
    have v := h i.val i.isLt.le
    rw [LateSign.early _ _ _ (show i.val ≤ n by omega)] at v
    exact v
  apply ket_ext
  rintro (_|i)
  · have e : A *ᵥ start n = B *ᵥ start n := r 0
    have j := h (n+1) le_rfl
    rw [LateSign.wrap,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
      Matrix.mulVec_smul,Matrix.mulVec_smul,e,add_right_inj] at j
    exact smul_right_injective _ (show (b:ℂ) ≠ 0 by exact_mod_cast p.ne') j
  exact r i

theorem dates (c : Split f (n+1) a b z) (p : 0 < b) (h : i ≤ n+2) :
    frame f n a b *ᵥ orbit n a b z i = f i := by
  have r (j : ℕ) (e : j ≤ n+1) : frame f n a b *ᵥ orbit n a b z j = f j := by
    rcases e.eq_or_lt with rfl|g
    · rw [LateSign.wrap,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        LateSign.start,LateSign.extra,column,column]
      exact expand f _ _ p
    rw [LateSign.early _ _ _ (show j ≤ n by omega),column]
    rfl
  rcases h.eq_or_lt with rfl|h
  · rw [LateSign.relation n c.norm,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
      Matrix.mulVec_sub,Matrix.mulVec_smul,r _ (by omega),r _ (by omega),r _ (by omega)]
    exact c.next.symm
  exact r _ (by omega)

end ClockNetwork.LastForm
