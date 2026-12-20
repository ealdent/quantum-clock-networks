import Formal.ClockLampTrialsVariation

/-!
Partial reporting at arbitrary finite horizons. Only
monotonicity of the already reported answer probabilities
is required. This relaxes prefix consistency.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

structure Process (Y : Type) where
  step : ℕ → Trial Y
  keep : ∀ x, Valid x → ∀ r, Monotone (fun n => (step n).hit x r)

def fixed (D : Trial Y) : Process Y := ⟨fun _ => D,fun _ _ _ _ _ _ => le_rfl⟩

namespace Process

def majority (D : Process Y) (x : Table) (r : Y) :=
  ∃ n, 1/2 < (D.step n).hit x r

theorem unique (D : Process Y) (h : Valid x) {r s : Y}
    (f : D.majority x r) (g : D.majority x s) : r = s := by
  obtain ⟨n,u⟩ := f
  obtain ⟨m,v⟩ := g
  by_contra d
  have b := D.keep x h r (le_max_left n m)
  have c := D.keep x h s (le_max_right n m)
  linarith only [u,v,b,c,(D.step (max n m)).conflict h d]

theorem persists (D : Process Y) (h : Valid x) {r : Y} (b : D.majority x r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, Valid y → (∀ j s, |y j s - x j s| ≤ ε) → D.majority y r := by
  obtain ⟨n,v⟩ := b
  let A := D.step n
  let e := (A.hit x r - 1/2)/((A.calls:ℝ)+1)
  have l : 0 < A.hit x r - 1/2 := sub_pos.mpr v
  have k : 0 < e := by unfold e; positivity
  have q : ((A.calls:ℝ)+1)*e = A.hit x r - 1/2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨e,k,fun y g d => ⟨n,?_⟩⟩
  have w := abs_le.mp (A.variation h g k.le d r)
  change 1/2 < A.hit y r
  linarith only [w.1,k,q]

end Process

def Better (a : ℝ) (P : LampMirror.Task Y) :=
  ∃ D : Process Y, ∀ μ ν, Calibrated μ ν a → ∀ t f b,
    D.majority (column μ ν a t f b) (P μ ν t f b)

end ClockNetwork.LampTrials
