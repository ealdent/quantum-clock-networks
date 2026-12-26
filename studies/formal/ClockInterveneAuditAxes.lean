import Formal.ClockInterveneAuditScore

/-! A stationary example attaining the weighted bound. There are no hidden systems. This proves sharpness across prediction rules, without a constraint on the raw label frequencies. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
namespace Example
def model (q : Question m) (o : Bool) := if o then leading 1 q else 1 - leading 1 q

theorem prediction (q : Question m) : Prob (model q) := by
  constructor
  · intro i
    cases i <;> simp only [model,leading] <;> split_ifs <;> norm_num
  simp [model]

theorem first (q : Question m) :
    wins difference model q true ↔ rank q < 1 := by
  constructor
  · intro h
    by_contra k
    have x : 0 < q.1.val ∧ 0 < q.2.val := by unfold rank at k; omega
    let j : Question m := (⟨q.1.val-1,by omega⟩,⟨q.2.val-1,by omega⟩)
    have w := h j (fun e => by have := congrArg (fun i => i.1.val) e; dsimp [j] at this; omega)
      (by rw [same_difference]; dsimp [j]; omega)
    simp only [model,if_true,leading,if_neg k] at w
    split_ifs at w <;> linarith
  intro h j z e
  have t := same_difference.mp e
  have g := first_ne e z
  have v : ¬ rank j < 1 := by unfold rank at *; omega
  simp [model,leading,v,h]

def device : Detector Unit Bool :=
  ⟨fun o => if o then diagOne else 0,
   fun o => by cases o; exact null_pos; exact identity_pos _,
   by simp⟩

theorem calm (R : Table (Question m × Unit)) :
    Invariant (ignoreLabel (fun _ => 0)) R := fun _ _ h => (h rfl).elim

theorem answers (R : Table (Question m × Unit)) (q : Question m) (o : Bool) :
    trial device 0 0 0 R (q,o) = if o then (R (q,()) (q,())).re else 0 := by
  rw [trial,reads]
  cases o <;> simp [Detector.output,device,weight,diagOne,block,applyGate,Pulse.kick,unit_modulus]

theorem chance (R : Table (Question m × Unit)) :
    pass model (trial device 0 0 0 R) =
      ∑ q, leading 1 q * (R (q,()) (q,())).re := by
  rw [pass,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro q _
  simp [answers,first,leading]

variable [NeZero m]

theorem size : ∑ q : Question m, leading 1 q = (m:ℝ)*m * ceiling m := by
  have h := NeZero.pos m
  have g : 0 < (m:ℝ) := by exact_mod_cast h
  rw [counted,ceiling,mul_div_cancel₀ _ (by positivity : (m:ℝ)*m ≠ 0)]
  rw [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub (show 1 ≤ m + m by omega)]
  push_cast
  ring
end Example
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
