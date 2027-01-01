import SplitRepeatAct

/-! # Highest coefficient along a constant metric variation -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- The coefficient in a specified degree, possibly zero, with no terms above it. -/
def Lead (f : ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ p : Polynomial ℝ, (∀ t, f t = p.eval t) ∧ p.natDegree ≤ m ∧ p.coeff m = a

namespace Lead
open Polynomial
variable {f g : ℝ → ℝ} {a b : ℝ} {m r : ℕ}

theorem const (a : ℝ) : Lead (fun _ => a) 0 a :=
  ⟨C a,fun _ => by simp,by simp,by simp⟩

theorem time : Lead (fun t => t) 1 1 := ⟨X,fun _ => by simp,by simp,coeff_X_one⟩

theorem add (h : Lead f m a) (k : Lead g m b) : Lead (fun t => f t + g t) m (a+b) := by
  obtain ⟨p,hp,dp,rfl⟩ := h
  obtain ⟨q,hq,dq,rfl⟩ := k
  exact ⟨p+q,fun t => by simp only [hp,hq,eval_add],natDegree_add_le_of_degree_le dp dq,coeff_add _ _ _⟩

theorem sub (h : Lead f m a) (k : Lead g m b) : Lead (fun t => f t - g t) m (a-b) := by
  obtain ⟨p,hp,dp,rfl⟩ := h
  obtain ⟨q,hq,dq,rfl⟩ := k
  exact ⟨p-q,fun t => by simp only [hp,hq,eval_sub],natDegree_sub_le _ _ |>.trans (max_le dp dq),
    by rw [coeff_sub]⟩

theorem mul (h : Lead f m a) (k : Lead g r b) : Lead (fun t => f t * g t) (m+r) (a*b) := by
  obtain ⟨p,hp,dp,rfl⟩ := h
  obtain ⟨q,hq,dq,rfl⟩ := k
  exact ⟨p*q,fun t => by simp only [hp,hq,eval_mul],natDegree_mul_le.trans (Nat.add_le_add dp dq),
    coeff_mul_add_eq_of_natDegree_le dp dq⟩

theorem scale (b : ℝ) (h : Lead f m a) : Lead (fun t => b * f t) m (b*a) := by
  simpa only [zero_add] using (const b).mul h

theorem higher (h : Lead f m a) (he : m < r) : Lead f r 0 := by
  obtain ⟨p,hp,dp,_⟩ := h
  exact ⟨p,hp,dp.trans he.le,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt dp he)⟩

theorem line (a b : ℝ) : Lead (fun t => a + t*b) 1 b := by
  simpa only [zero_add,one_mul] using ((const a).higher (show 0 < 1 by decide)).add
    (time.mul (const b))

theorem sum {α : Type} (S : Finset α) {f : α → ℝ → ℝ} {b : α → ℝ}
    (h : ∀ i ∈ S, Lead (f i) m (b i)) :
    Lead (fun t => ∑ i ∈ S, f i t) m (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,fun _ => by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem unique_zero (h : Lead f 0 a) (t : ℝ) : f t = a := by
  obtain ⟨p,hp,dp,rfl⟩ := h
  rw [hp]
  exact (congrArg (Polynomial.eval t) (eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero dp))).trans eval_C

theorem down (h : Lead f (m+1) a) (e : ∀ t, HasDerivAt f (g t) t) :
    Lead g m (a * ((m:ℝ)+1)) := by
  obtain ⟨p,hp,dp,rfl⟩ := h
  refine ⟨derivative p,fun t => ?_,(natDegree_derivative_le _).trans
    (Nat.sub_le_iff_le_add.mpr dp), coeff_derivative _ _⟩
  rw [funext hp] at e
  exact (e t).unique (p.hasDerivAt t)

end Lead

#print axioms Lead.const
#print axioms Lead.time
#print axioms Lead.add
#print axioms Lead.sub
#print axioms Lead.mul
#print axioms Lead.scale
#print axioms Lead.higher
#print axioms Lead.line
#print axioms Lead.sum
#print axioms Lead.unique_zero
#print axioms Lead.down

end ADM.Split.Repeat
