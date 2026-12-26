import Formal.ClockField
import Formal.ClockSignal

/-!
Joint statistics of the programs and records in one normalized ground
state. Reading out a program bit never changes the law of which clocks
are active or which neighbour is earlier.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B]
variable (F : Board G B) (h : Field V)

def ground : Wave G B := family F h (level (fixed G))

def prob (P : (V → Bool) → State G B → Prop) : ℝ :=
  ∑ p, ∑ a, if P p a then Complex.normSq (ground F h p a) else 0

variable (track : Track G)
include track

theorem branch (p : V → Bool) (a : State G B) :
    ground F h p a = init h p * Token.ground (run F p) a := by
  simp only [ground,family,Token.ground,flat,level,count_independent track (run F p)]
  split <;> ring

theorem law (P : (V → Bool) → State G B → Prop) :
    prob F h P = ∑ p, Complex.normSq (init h p) * Token.chance (run F p) (P p) := by
  unfold prob Token.chance
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [branch F h track,Complex.normSq_mul]; split <;> simp

theorem normalized [Nonempty V] :
    (∑ p, weight (ground F h p)) = 1 ∧ energy F h (ground F h) = 0 := by
  refine ⟨?_,family_zero _ _ _⟩
  calc
    _ = weight (init h) := by
      refine sum_congr rfl fun p _ => ?_
      rw [show ground F h p = fun a => init h p * Token.ground (run F p) a from
        funext (branch F h track p), weight_scale,Token.unit,mul_one]
    _ = 1 := init_unit h

theorem independent (P : (V → Bool) → Prop) (Q : State G B → Prop)
    (r : ℝ) (same : ∀ p, P p → Token.chance (run F p) Q = r) :
    prob F h (fun p a => P p ∧ Q a) =
      (∑ p, if P p then Complex.normSq (init h p) else 0) * r := by
  rw [law F h track,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases e : P p
  · simp only [e,true_and,if_true,same p e]
  simp [e,Token.chance]

theorem unchanged (P : (V → Bool) → Prop) (Q : State G B → Prop)
    (shape : ∀ t x y, Same x y → (Q (t,x) ↔ Q (t,y))) (q : V → Bool) :
    prob F h (fun p a => P p ∧ Q a) =
      (∑ p, if P p then Complex.normSq (init h p) else 0) * Token.chance (run F q) Q := by
  apply independent F h track
  intro p _
  rw [sample track,sample track]
  congr 2
  refine sum_congr rfl fun z _ => ?_
  have e : Q (answer track (run F p) z).val ↔ Q (answer track (run F q) z).val :=
    shape _ _ _ (response_same track _ _ z)
  simp only [e]

theorem input (i : V) (b : Bool) (Q : State G B → Prop)
    (r : ℝ) (same : ∀ p, p i = b → Token.chance (run F p) Q = r) :
    prob F h (fun p a => p i = b ∧ Q a) = Complex.normSq (h.amp i b) * r := by
  rw [independent F h track (fun p => p i = b) Q r same]
  congr 1
  refine Eq.trans ?_ (binary_prior h i b)
  exact sum_congr rfl (fun p _ => by by_cases e : p i = b <;> simp [e])

theorem marginal [Nonempty V] (i : V) (b : Bool) :
    prob F h (fun p _ => p i = b) = Complex.normSq (h.amp i b) := by
  have e (p : V → Bool) (_ : p i = b) : Token.chance (run F p) (fun _ => True) = 1 := by
    simpa only [Token.chance,if_true,weight] using Token.unit (run F p)
  simpa only [and_true,mul_one] using input F h track i b _ 1 e

def forward (G : SimpleGraph V) (i : V) : Board G Bool :=
  fun k c => Circle.relay G i c k

omit track [Fintype V] [Fintype B] in
theorem run_forward (G : SimpleGraph V) (i : V) (p : V → Bool) :
    run (forward G i) p = Circle.relay G i (p i) := by
  funext j m
  by_cases e : j = i <;> simp [run,forward,Circle.relay,e]

omit [Fintype B] in
theorem record (i : V) (b : Bool) (Q : State G Bool → Prop) :
    prob (forward G i) h (fun p a => p i = b ∧ Q a) =
      Complex.normSq (h.amp i b) * Token.chance (Circle.relay G i b) Q := by
  apply input _ _ track
  intro p e; rw [run_forward,e]

end ClockNetwork.Program
