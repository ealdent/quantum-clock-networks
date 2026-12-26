import Formal.ClockInterveneTranscript
import Mathlib.Analysis.Complex.Exponential

/-!
Remove any waits under the specified generator, even when their lengths
depend on the record so far. The identical intervention network remains.
This statement does not remove its wiring, order or initial conditions.
-/
noncomputable section
namespace ClockNetwork.Intervene.Sector
open Complex

variable {X O : Type} {H : X → ℝ}

/-- Conjugation by exp(-iHt) in units with ℏ = 1. -/
def free (H : X → ℝ) (t : ℝ) (ρ : Table X) : Table X :=
  fun i j => exp (I*t*((H j : ℂ) - H i)) * ρ i j

theorem free_cut (H : X → ℝ) (t : ℝ) (ρ : Table X) :
    cut H (free H t ρ) = cut H ρ := by
  funext i j
  by_cases e : H i = H j <;> simp [cut, free, e]

theorem no_evolution {ρ : Table X} (s : Invariant H ρ) (t : ℝ) :
    free H t ρ = ρ := by
  funext i j
  by_cases e : H i = H j
  · simp [free, e]
  simp [free, s i j e]

/-- No transfer of coherence between different energies into an
equal-energy block. We do not need full covariance in the removal theorem. -/
def NoTransfer (H : X → ℝ) (f : Table X → Table X) :=
  ∀ ρ, cut H (f (cut H ρ)) = cut H (f ρ)

theorem no_transfer {f : Table X → Table X} (h : Respects H f) : NoTransfer H f := by
  intro ρ
  rw [h ρ, cut_eq (fixed _ _)]

theorem erase_input {f : Table X → Table X} (h : NoTransfer H f)
    {ρ σ : Table X} (e : cut H ρ = cut H σ) : cut H (f ρ) = cut H (f σ) := by
  rw [← h ρ, e, h σ]

def timed (H : X → ℝ) (f : Policy X O) (t : List O → ℝ) : Policy X O :=
  fun pre o ρ => f pre o (free H (t pre) ρ)

theorem erase_path (f : Policy X O) (hf : ∀ pre o, NoTransfer H (f pre o))
    (t : List O → ℝ) (pre path : List O) (ρ σ : Table X)
    (e : cut H ρ = cut H σ) :
    cut H (route (timed H f t) pre ρ path) = cut H (route f pre σ path) := by
  induction path generalizing pre ρ σ with
  | nil => exact e
  | cons o rest ih =>
    rw [route, route]
    apply ih
    exact erase_input (hf pre o) ((free_cut _ _ _).trans e)

/-- A single zero-wait, stationary-input account of every transcript.
The final wait can vary from leaf to leaf as well. -/
theorem erase_waits [Fintype X] (f : Policy X O) (hf : ∀ pre o, NoTransfer H (f pre o))
    (t : List O → ℝ) (last : ℝ) (ρ : Table X) (path : List O) (F : Table X)
    (hF : Invariant H F) :
    weight (free H last (route (timed H f t) [] ρ path)) F =
    weight (route f [] (cut H ρ) path) F := by
  rw [← invariant_read hF (free _ _ _), free_cut,
    erase_path f hf t [] path ρ (cut H ρ) (cut_eq (fixed H ρ)).symm, invariant_read hF]

/-- With the same source, changing the durations alone cannot change a
record. No assumption that the original input is already stationary. -/
theorem any_delays [Fintype X] (f : Policy X O) (hf : ∀ pre o, NoTransfer H (f pre o))
    (t u : List O → ℝ) (last last' : ℝ) (ρ : Table X) (path : List O) (F : Table X)
    (hF : Invariant H F) :
    weight (free H last (route (timed H f t) [] ρ path)) F =
    weight (free H last' (route (timed H f u) [] ρ path)) F := by
  rw [erase_waits f hf _ _ _ _ _ hF, erase_waits f hf _ _ _ _ _ hF]

end ClockNetwork.Intervene.Sector
