import SplitHistoryComparison

/-! # Explicit reference state, one clock and an unconditional comparison -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Moment (CellPoly speed variance)
open Finite (Space embed generator U normalCut realizes)
variable {f : R} {x : Space}
open scoped Classical

/-- The zero-occupation vector. -/
def emptyState : Space := lp.single (E:=fun _ => ℂ) 2 0 1

theorem empty_unit : ‖emptyState‖ = 1 := by
  rw [emptyState,lp.norm_single (by norm_num),norm_one]

def labels (f : R) (j : ℕ) := binaryFrame (apparatus f j).distinct

def measurement (f : R) (j : ℕ) : ThinFrame (labels f j) :=
  Classical.choice (thin_nonempty _)

/-- Success for a known initial state. The two hypotheses have equal
prior weight. The measurement and comparison do not depend on the branch. -/
def score (f : R) (x : Space) (j : ℕ) (s : ℝ) :=
  (apparatus f j).success (measurement f j) s x
    (fun a => U f 0 j ((labels f j).time a) x)

theorem score_eq (hx : ‖x‖ = 1) (f : R) (j : ℕ) (s : ℝ) :
    score f x j s = 1 - ‖⟪x,U f 0 j s x⟫_ℂ‖^2 / 2 :=
  (apparatus f j).score (measurement f j) (cut_symmetric f j) (cut_dynamics f j) s hx

theorem empty_comparison (hf : f ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    ∃ a : ℝ, 1/2 < a ∧ a < 1 ∧
      Tendsto (fun j => score f emptyState j (t / speed j)) atTop (𝓝 a) :=
  ⟨_,(advantage hf ht).1,(advantage hf ht).2,
    comparison (apparatus f) (measurement f) empty_unit t⟩

#print axioms empty_unit
#print axioms measurement
#print axioms score_eq
#print axioms empty_comparison

end ADM.Split.Clock
