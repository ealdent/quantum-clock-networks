import Formal.ClockToneReadPrivate

/-!
On the first half only, apply a diagonal phase proportional
to the local energy. This preserves total energy on every
input, even outside the encoded subspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}
open Witness Selection Monitor

def turn (r s : ℝ) : Operator Site where
  toFun v i := spin (energy r i*s) * v i
  map_add' _ _ := by funext i; exact mul_add ..
  map_smul' _ _ := by funext i; exact mul_left_comm ..

def twist (r s : ℝ) : Operator Joint := joined (turn r s) 0

theorem action (r s : ℝ) (v : Joint → ℂ) (i : Joint) :
    twist r s v i = spin (energy r i.1*s) * v i := by simp [twist,joined,turn]

theorem compose (r s t : ℝ) (v : Joint → ℂ) :
    twist r s (twist r t v) = twist r (s+t) v := by
  funext i
  rw [action,action,action,mul_add,add,mul_assoc]

theorem zero (r : ℝ) (v : Joint → ℂ) : twist r 0 v = v := by
  funext i
  simp [action,spin,rotation]

theorem undone (r s : ℝ) (v : Joint → ℂ) : twist r (-s) (twist r s v) = v := by
  rw [compose,neg_add_cancel,zero]

theorem preserves (r s : ℝ) (v : Joint → ℂ) : weight (twist r s v) = weight v := by
  simp [weight,action,Complex.normSq_eq_norm_sq,unit]

theorem unchanged (r s : ℝ) (v : Joint → ℂ) :
    twist r s (totalLaw r v) = totalLaw r (twist r s v) := by
  funext ⟨i,j⟩
  rw [action,value,value,action,mul_left_comm]

theorem evolves (r β t s : ℝ) :
    twist r s (state r β t) = state r β (t+s) := by
  funext ⟨i,j⟩
  rw [action,state,state,entry,entry]
  by_cases e : i=j
  · rw [if_pos e,if_pos e]
    have z : spin 0 = 1 := by simp [spin,rotation]
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;>
      simp only [source,Apparatus.product,energy,bit,Bool.false_eq_true,if_false,if_true,
        mul_add,add_mul,one_mul,zero_mul,zero_add,add_zero,add,z]
    all_goals ring
  rw [if_neg e,if_neg e,mul_zero]

end ClockNetwork.ToneRead
