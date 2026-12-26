import Formal.ClockResidentWalsh

/-! The visible basis consists of a legal flag pattern and one parity
sign per cell. Suppress the persistent registers, whose amplitudes
factor out in the ideal state. R includes any unobserved degrees of
freedom. We use mass one per word, before dividing by the word count. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open StillGround Finset
variable {n : ℕ} {R : Type} [Fintype R]

abbrev Word (n : ℕ) := Legal n × Mask n
abbrev State (n : ℕ) (R : Type) := Word n → R → ℂ
def label (w : Word n) := keep w.1.val w.2

def lamps : State n (Mask n) := fun w x => H (label w) x
def marks : State n (Mask n) := fun w s => if s = label w then 1 else 0

def gap (F : State n R) (w v : Word n) :=
  Law.mass (fun r => F w r - F v r)

theorem zero_gap (F : State n R) (w v : Word n) :
    gap F w v = 0 ↔ F w = F v := by
  rw [gap,Law.zero_mass]
  exact sub_eq_zero

/-- These are tests of the notebook alone. The second and third
requirements rule out the difference outcome on one bit when the
other bits enable it. No value of an unseen source is specified. -/
structure Checks (F : State n R) : Prop where
  uniform : ∀ w, Law.mass (F w) = 1
  dark : ∀ a t i, a.val i = false → gap F (a,t) (a,StillGround.flip i t) = 0
  enabled : ∀ a b t i, b.val = StillGround.flip i a.val → t i = false →
    gap F (a,t) (b,t) = 0

theorem same (F : State n R) (h : ∀ v w, label v = label w → F v = F w)
    (mass : ∀ w, Law.mass (F w) = 1) : Checks F := by
  refine ⟨mass,?_,?_⟩
  · intro a t i d
    apply (zero_gap _ _ _).mpr
    apply h
    funext j
    by_cases e : j = i <;> simp [label,keep,StillGround.flip,e,d]
  · intro a b t i e d
    apply (zero_gap _ _ _).mpr
    apply h
    funext j
    by_cases k : j = i <;> simp [label,keep,StillGround.flip,k,e,d]

theorem marked : Checks (marks (n := n)) :=
  same marks (fun _ _ e => by funext s; simp [marks,e])
    (fun w => by simp [marks,Law.mass,apply_ite Complex.normSq])

theorem transformed (w : Word n) : change (lamps w) = marks w := by
  funext s
  exact orthogonal s (label w)

theorem original : Checks (lamps (n := n)) :=
  same lamps (fun _ _ e => by funext x; simp [lamps,e])
    (fun w => by rw [← unchanged,transformed]; exact marked.uniform w)

/-- Any linear functional on the visible rows has the same squared
norm. Extra indices (e.g. the persistent words) can be included in I.
This compares all local quadratic forms, not just the ordinary counts. -/
theorem observer {I : Type} [Fintype I] (w : I → Word n) (c : I → ℂ) :
    Law.mass (fun x => ∑ i, c i * lamps (w i) x) =
      Law.mass (fun s => ∑ i, c i * marks (w i) s) := by
  rw [← unchanged]
  apply congrArg Law.mass
  funext s
  simp only [← transformed,change,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ClockNetwork.Resident.Ring.Label
