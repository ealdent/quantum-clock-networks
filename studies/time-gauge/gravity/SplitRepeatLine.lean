import SplitRepeatLead

/-! # Extracting a Wick polynomial by nested translations -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

def line (x v : ι → ℝ) (t : ℝ) := fun a => x a + t * v a

theorem word_at (x v : ι → ℝ) (l : List ι) (t : ℝ) :
    HasDerivAt (fun s => mono (line x v s) l) (tangent (line x v t) v l) t := by
  induction l with
  | nil => simpa [mono,tangent] using hasDerivAt_const t (1:ℝ)
  | cons a l ih =>
    have h : HasDerivAt (fun s => line x v s a) (v a) t := by
      simpa [line] using ((hasDerivAt_id' t).mul_const (v a)).const_add (x a)
    simpa only [tangent_cons,mono_cons] using h.mul ih

theorem at_line (x v : ι → ℝ) (P : Block ι) (t : ℝ) :
    HasDerivAt (fun s => P.eval (line x v s)) ((traced v P).eval (line x v t)) t := by
  simp only [traced,Block.eval_collect,Block.eval_scale,eval_per,Block.eval_atom]
  exact HasDerivAt.fun_sum (A:=fun i s => P.c i * mono (line x v s) (P.w i))
    (fun i _ => (word_at x v _ _).const_mul _)

theorem evaluated {m : ℕ} {P : Block ι} {x v : ι → ℝ} {b : ℝ}
    (h : Lead (fun s => P.eval (line x v s)) m b) :
    ((traced v)^[m] P).eval x = (m.factorial:ℝ) * b := by
  induction m generalizing P b with
  | zero =>
    have e : line x v 0 = x := by funext a; simp [line]
    simpa only [e,Function.iterate_zero_apply,Nat.factorial_zero,Nat.cast_one,one_mul] using h.unique_zero 0
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih (h.down (at_line x v P)),Nat.factorial_succ]
    push_cast
    ring

theorem Varies.leading {m : ℕ} {P Q : Block ι} {Z : A} {F : Family ι A} {v : ι → ℝ}
    (h : Varies F Z v) (hb : ∀ x, Lead (fun t => P.eval (line x v t)) m (Q.eval x)) :
    (act Z)^[m] (P.wick F) = (m.factorial:ℂ) • Q.wick F := by
  rw [h.iter,←Complex.ofReal_natCast,←Block.wick_scale]
  apply wick_ext
  intro x
  rw [evaluated (hb x), Block.eval_scale]

theorem Varies.stationary {P : Block ι} {Z : A} {F : Family ι A} {v : ι → ℝ}
    (h : Varies F Z v) (hb : ∀ x, Lead (fun t => P.eval (line x v t)) 1 0) :
    act Z (P.wick F) = 0 := by
  rw [h.wick]
  apply wick_zero
  intro x
  exact (evaluated (hb x)).trans (mul_zero _)

#print axioms word_at
#print axioms at_line
#print axioms evaluated
#print axioms Varies.leading
#print axioms Varies.stationary

end ADM.Split.Repeat
