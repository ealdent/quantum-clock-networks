import Formal.ClockLampTrialsSampling

/-!
Use one batch per contrast in a fixed list of settings.
The decoder sees only the vector of sample differences.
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
variable {I : Type} {n : ℕ} (s : I → ℝ) (D : (I → ℝ) → Y)

def schedule (n : ℕ) : List I → (I → ℝ) → Trial Y
  | [], u => .report (D u)
  | i :: l, u => batch (s i) (fun z => schedule n l (Function.update u i (z/n))) n 0

def values (x : Table) (i : I) := x true (s i) - x false (s i)

theorem cost (n : ℕ) (l : List I) (u : I → ℝ) :
    (schedule s D n l u).calls = l.length * (2*n) := by
  induction l generalizing u with
  | nil => simp [schedule,Trial.calls]
  | cons i l h =>
    rw [schedule,List.length_cons,add_mul,one_mul]
    exact batch_cost _ (fun _ => h _) _ _

theorem accuracy (g : Valid x) (b : 0 < n) (e : 0 < ε) (r : Y)
    (j : ∀ w, (∀ i, |w i - values s x i| ≤ ε) → D w = r)
    (l : List I) (u : I → ℝ) (m : ∀ i ∉ l, |u i - values s x i| ≤ ε) :
    1 - (l.length:ℝ)*(2*Real.exp (-(n:ℝ)*ε^2)) ≤ (schedule s D n l u).hit x r := by
  induction l generalizing u with
  | nil =>
    have v := j u (fun i => m i (by simp))
    simp [schedule,Trial.hit,v]
  | cons i l h =>
    rw [schedule,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub]
    apply sample (s i) g b e (sub_le_self _ (by positivity))
    intro z k
    refine h _ (fun u l' => ?_)
    by_cases q : u = i
    · subst u
      rw [Function.update_self]
      exact k
    rw [Function.update_of_ne q]
    exact m u (by simp [l',q])

end ClockNetwork.LampTrials
