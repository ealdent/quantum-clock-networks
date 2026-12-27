import Formal.ClockInterveneSector

/-!
A single stationary replacement for all adaptive experiments, including
all intermediate records. Branches are unnormalized. No independence from
earlier outcomes need be imposed on a subsequent decision rule.
-/
noncomputable section
namespace ClockNetwork.Intervene.Sector
open scoped ComplexConjugate
open Complex Finset

variable {X O J : Type} {H : X → ℝ}

/-- A subchannel, including the record value if desired, respects
pinching. This formulation also covers sums of fine-grained outcomes. -/
def Respects (H : X → ℝ) (f : Table X → Table X) :=
  ∀ ρ, f (cut H ρ) = cut H (f ρ)

def branch [Fintype X] [Fintype J] (K : J → Table X) (ρ : Table X) : Table X :=
  fun i j => ∑ a, ∑ b, ∑ k, K k i a * conj (K k j b) * ρ a b

/-- Each retained Kraus path exchanges a fixed amount of energy.
In particular this includes energy-conserving local gates and projectors. -/
theorem shift_branch [Fintype X] [Fintype J] (K : J → Table X) (gap : J → ℝ)
    (h : ∀ k i a, K k i a ≠ 0 → H i - H a = gap k) :
    Respects H (branch K) := by
  intro ρ
  funext i j
  simp only [branch, cut]
  by_cases e : H i = H j
  · rw [if_pos e]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
    by_cases l : K k i a = 0
    · simp [l]
    by_cases r : K k j b = 0
    · simp [r]
    rw [if_pos (show H a = H b by linarith only [e, h k i a l, h k j b r])]
  rw [if_neg e]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun k _ => ?_
  by_cases l : K k i a = 0
  · simp [l]
  by_cases r : K k j b = 0
  · simp [r]
  have u : H a ≠ H b := fun v => e (by linarith only [v, h k i a l, h k j b r])
  simp [u]

/-- Choose a branch map from the preceding transcript (newest first)
and the outcome being tested. Histories can carry private settings. -/
abbrev Policy (X O : Type) := List O → O → Table X → Table X

def route (f : Policy X O) (pre : List O) (ρ : Table X) : List O → Table X
  | [] => ρ
  | o :: rest => route f (o :: pre) (f pre o ρ) rest

theorem all_paths (f : Policy X O) (hf : ∀ pre o, Respects H (f pre o))
    (pre : List O) (ρ : Table X) (path : List O) :
    route f pre (cut H ρ) path = cut H (route f pre ρ path) := by
  induction path generalizing pre ρ with
  | nil => rfl
  | cons o rest ih => rw [route, route, hf pre o, ih]

/-- All transcripts, including all conditional follow-up experiments,
have the same unnormalized weights. This also holds at the empty path. -/
theorem transcript [Fintype X] (f : Policy X O) (hf : ∀ pre o, Respects H (f pre o))
    (ρ : Table X) (path : List O) (F : Table X) (hf' : Invariant H F) :
    weight (route f [] (cut H ρ) path) F = weight (route f [] ρ path) F := by
  rw [all_paths f hf, invariant_read hf']

/-- A single replacement at the same dimension with the same controls.
Any further preparation constraints are allowed if preserved by this cut. -/
theorem one_source [Fintype X] (H : X → ℝ) (ρ : Table X) (s : State ρ)
    (allowed : Table X → Prop) (inClass : allowed ρ)
    (closed : ∀ σ, State σ → allowed σ → allowed (cut H σ)) :
    ∃ τ, State τ ∧ allowed τ ∧ Invariant H τ ∧
      ∀ (A : Type) (f : Policy X A), (∀ pre o, Respects H (f pre o)) →
      ∀ (path : List A) (F : Table X), Invariant H F →
        weight (route f [] τ path) F = weight (route f [] ρ path) F := by
  refine ⟨cut H ρ, cut_state H s, closed ρ s inClass, fixed H ρ, ?_⟩
  intro A f hf path F hF
  exact transcript f hf ρ path F hF

/-- This conclusion concerns only the input. If the actual instrument
is covariant, each retained branch also stays block diagonal. -/
theorem all_records_fixed (f : Policy X O) (hf : ∀ pre o, Respects H (f pre o))
    {ρ : Table X} (s : Invariant H ρ) (path : List O) :
    Invariant H (route f [] ρ path) := by
  have h := all_paths f hf [] ρ path
  rw [cut_eq s] at h
  exact h.symm ▸ fixed H (route f [] ρ path)

end ClockNetwork.Intervene.Sector
