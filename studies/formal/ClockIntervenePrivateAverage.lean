import Formal.ClockIntervenePrivateBody

/-! A full period of equally likely private choices erases the dependence when one of the two commands is ignored, even with all four device components still accessible. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Correlation
open Pattern
variable {l : ℕ}
def liftIndex (m : ℕ) := Fin.castLEEmb (show m ≤ 2*m by omega)
def mode (j : Fin m) (a : Fin (2*m)) := Ladder.χ (liftIndex m j) a

theorem char_turn (j : Fin m) (a : Fin (2*m)) :
    mode j a = localTurn (Pattern.tick m) a (j.val:ℝ) := by
  rw [mode,Ladder.χ,Ladder.powers,Ladder.mode,localTurn]
  congr 1
  change 4*(↑(j.val*a.val : ℕ):ℝ)/(↑(2*m : ℕ):ℝ) = _
  have h : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := j.isLt; omega)
  push_cast
  unfold Pattern.tick
  field_simp
  ring

theorem erased [NeZero m] {i j : Fin m} (h : i ≠ j) :
    ∑ a, mode i a * conj (mode j a) = 0 := by
  have z : liftIndex m i ≠ liftIndex m j := fun e => h ((liftIndex m).injective e)
  simp only [mode,Ladder.orthogonality,diagOne,if_neg z,mul_zero]

theorem phase_split (q : Question (2*m)) (x y : Device m) :
    setup m q x y =
    (mode x.1.1 q.1 * conj (mode y.1.1 q.1)) *
    (mode x.1.2 q.2 * conj (mode y.1.2 q.2)) *
    cut L (freshSource (Fin m)) x y := by
  unfold setup reading
  have u (v : Device m) :
      (Pulse.wave ∘ phase (fun x => P x.1) (fun x => Q x.1) (Pattern.tick m) q) v =
      mode v.1.1 q.1 * mode v.1.2 q.2 := by
    rw [char_turn,char_turn]
    exact factors _ _ _ q v
  simp only [cut,drive,Pulse.kick,u,map_mul]
  split <;> ring

theorem ignore_first [NeZero m] (b : Fin (2*m)) (x y : Device m) :
    ∑ a, setup m (a,b) x y = ∑ _ : Fin (2*m), base m x y := by
  by_cases h : x.1.1 = y.1.1
  · exact sum_congr rfl fun _ _ => same_entry _ (Or.inl h)
  have n : x ≠ y := fun k => h (k ▸ rfl)
  simp only [phase_split,← sum_mul,erased h,zero_mul,base,if_neg n,sum_const_zero]

theorem ignore_second [NeZero m] (a : Fin (2*m)) (x y : Device m) :
    ∑ b, setup m (a,b) x y = ∑ _ : Fin (2*m), base m x y := by
  by_cases h : x.1.2 = y.1.2
  · exact sum_congr rfl fun _ _ => same_entry _ (Or.inr (Or.inl h))
  have n : x ≠ y := fun k => h (k ▸ rfl)
  simp only [phase_split,← sum_mul,← mul_sum,erased h,mul_zero,zero_mul,base,if_neg n,
    sum_const_zero]

theorem missing_first [NeZero m] (b c : Fin (2*m)) (x y : Device m) :
    ∑ a, conditioned m (2*m) ((a,b),x) ((a,c),y) =
    ∑ a, separateInput m (2*m) ((a,b),x) ((a,c),y) := by
  by_cases h : b = c
  · subst c
    simp only [conditioned,separateInput,scheduled,if_true,← mul_sum,ignore_first]
  simp [conditioned,separateInput,scheduled,h]

theorem missing_second [NeZero m] (b c : Fin (2*m)) (x y : Device m) :
    ∑ a, conditioned m (2*m) ((b,a),x) ((c,a),y) =
    ∑ a, separateInput m (2*m) ((b,a),x) ((c,a),y) := by
  by_cases h : b = c
  · subst c
    simp only [conditioned,separateInput,scheduled,if_true,← mul_sum,ignore_second]
  simp [conditioned,separateInput,scheduled,h]

theorem same_source [NeZero m] :
    right (conditioned m (2*m)) = base m := by
  rw [← reduction (independent_input m (2*m))]
  funext x y
  rw [right,right,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => missing_second i i x y

theorem base_state [NeZero m] : State (base m) := by
  rw [← same_source]
  exact right_state actual.1

theorem baseline [NeZero m] [NeZero l] :
    State (separateInput m l) ∧
    Invariant (ignoreLabel (fun x => H x + K x)) (separateInput m l) ∧
    left (separateInput m l) = commands l true true := by
  refine ⟨valid (fun _ => base_state),stationary ?_,uniform_labels (fun _ => base_state)⟩
  intro q x y e
  have g : x ≠ y := fun h => e (by rw [h])
  exact if_neg g

end Correlation
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
