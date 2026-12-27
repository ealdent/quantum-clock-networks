import Formal.ClockTrialsOpen
import Formal.ClockTrialsTail

/-!
At a fixed setting, the number of yes answers is a
sufficient input to the next step of this scheme. The
recurrence is implemented by exactly n binary queries.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
variable {x : Table J} {F : Law J Y} {k : ℕ} {u v : Y}
variable {R : Type} {n : ℕ} (q : R → J × ℝ) (D : (R → ℝ) → Y)

def repeatAt (a : J × ℝ) (F : ℝ → Law J Y) (n : ℕ) (z : ℝ) : Law J Y :=
  fun x y => LampTrials.average (x a.1 a.2) 0 (fun i => F i x y) n z

theorem implemented (a : J × ℝ) {G : ℝ → Law J Y} (w : ∀ z, Tree k (G z))
    (n : ℕ) (z : ℝ) : Tree (k+n) (repeatAt a G n z) := by
  induction n generalizing z with
  | zero => exact w z
  | succ n ih =>
    have l : repeatAt a G (n+1) z = step (fun x => x a.1 a.2)
        (repeatAt a G n (z+1)) (repeatAt a G n z) := by
      funext x y
      simp only [step,repeatAt,LampTrials.average,zero_mul,sub_zero,one_mul,zero_add]
    rw [l]
    simpa only [max_self,Nat.add_assoc] using Tree.ask a.1 a.2 (ih (z+1)) (ih z)

def schedule (n : ℕ) : List R → (R → ℝ) → Law J Y
  | [], w => report (D w)
  | i :: l, w => repeatAt (q i)
      (fun z => schedule n l (Function.update w i (z/n))) n 0

theorem cost (n : ℕ) (l : List R) (w : R → ℝ) :
    Tree (l.length*n) (schedule q D n l w) := by
  induction l generalizing w with
  | nil => rw [List.length_nil,zero_mul,schedule]; exact .done _
  | cons i l ih =>
    rw [List.length_cons,add_mul,one_mul,schedule]
    exact implemented _ (fun _ => ih _) _ _

def read (x : Table J) (i : R) := x (q i).1 (q i).2

theorem success (g : Valid x) (b : 0 < n) (e : 0 < ε) (r : Y)
    (j : ∀ w, (∀ i, |w i - read q x i| ≤ ε) → D w = r)
    (l : List R) (w : R → ℝ) (m : ∀ i ∉ l, |w i - read q x i| ≤ ε) :
    1 - (l.length:ℝ)*(2*Real.exp (-2*n*ε^2)) ≤ schedule q D n l w x r := by
  induction l generalizing w with
  | nil =>
    have v := j w (fun i => m i (by simp))
    simp [schedule,report,v]
  | cons i l h =>
    rw [schedule,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub]
    refine concentration (g _ _) e b (sub_le_self _ (by positivity))
      (fun z => (cost q D n l _).nonnegative g r) (fun z k => ?_)
    refine h _ (fun u l' => ?_)
    by_cases a : u = i
    · subst u
      rw [Function.update_self]
      exact k
    rw [Function.update_of_ne a]
    exact m u (by simp [l',a])

end ClockNetwork.ClockTrials
