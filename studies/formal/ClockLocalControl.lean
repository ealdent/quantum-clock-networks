import Formal.ClockSwitch

/-!
An explicit local way to produce the comparison state from a
single normalized fair-setting ground wave. It is a choice of
operation. The static Hamiltonian does not schedule its use.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle OrderBell EdgeBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {i : ZMod n} {v : Directions} {r s : Ket Bool} {w : Book n q}
variable (e : (n:ZMod q) ≠ 0)
include e
theorem first_setting {t : Ket Bool} (d : steady i v fair t r s w) (k : Bool) :
    steady i v (clamp k) t r s (setFirst k w (protocol i v).A) := by
  obtain ⟨u,h,g,rfl⟩ := (classification _ _ _ _ _ _ e w).mp d
  rw [first_write]
  exact (classification _ _ _ _ _ _ e _).mpr ⟨u,h,g,rfl⟩

theorem second_setting {p : Ket Bool} (d : steady i v p fair r s w) (l : Bool) :
    steady i v p (clamp l) r s (setSecond l w (protocol i v).B) := by
  obtain ⟨u,h,g,rfl⟩ := (classification _ _ _ _ _ _ e w).mp d
  rw [second_write]
  exact (classification _ _ _ _ _ _ e _).mpr ⟨u,h,g,rfl⟩

def controlled (i : ZMod n) (v : Directions) (w : Book n q) (k l : Bool) :=
  setSecond l (setFirst k w (protocol i v).A) (protocol i v).B

theorem implements (d : steady i v fair fair r s w) (k l : Bool) :
    steady i v (clamp k) (clamp l) r s (controlled i v w k l) ∧
    controlled i v w k l = setFirst k (setSecond l w (protocol i v).B) (protocol i v).A ∧
    ∀ a b, seen k l a b (controlled i v w k l) = 4*seen k l a b w := by
  have h := second_setting e (first_setting e d k) l
  refine ⟨h,(local_commute ..).symm,?_⟩
  intro a b
  have p := intervention e d k l a b (free_fair _) (free_fair _) h
  rw [weights e d,uniform,uniform] at p
  unfold controlled
  rw [← p]
  ring

theorem unchanged {p t : Ket Bool} (d : steady i v p t r s w) (l : Bool) (b : Reply) :
    (∑ k, ∑ a, seen k l a b w) =
      prob t l * weight (branch ((protocol i v).B l) s (reference n q) b) := by
  have f := probabilities e d
  have h : ∑ k, prob p k = 1 := p.unit
  simp only [f,← mul_sum,right_marginal,← sum_mul,h,one_mul]

theorem unchanged_first {p t : Ket Bool} (d : steady i v p t r s w) (k : Bool) (a : Reply) :
    (∑ l, ∑ b, seen k l a b w) =
      prob p k * weight (branch ((protocol i v).A k) r (reference n q) a) := by
  have f := probabilities e d
  have h : ∑ l, prob t l = 1 := t.unit
  simp only [f,← mul_sum,left_marginal,← sum_mul,h,mul_one]

end ClockNetwork.Notebook
