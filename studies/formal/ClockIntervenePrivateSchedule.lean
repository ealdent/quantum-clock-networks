import Formal.ClockIntervenePrivateResult

/-! Uniform classical choices need not be independent of the input. Prepare one stationary state per question and store the question in the two neutral registers. -/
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
def scheduled (f : Question l → Table A) : Table (Question l × A) :=
  fun x y => if x.1 = y.1 then (portion l:ℂ) * f x.1 x.2 y.2 else 0

theorem entry (f : Question l → Table A) (q : Question l) (i j : A) :
    block (scheduled f) q i j = (portion l:ℂ) * f q i j := if_pos rfl

def slot (q : Question l) (f : Table A) (x y : Question l × A) :=
  if x.1 = q ∧ y.1 = q then f x.2 y.2 else 0

theorem slot_pos (q : Question l) {f : Table A} (a : Positive f) : Positive (slot q f) := by
  obtain ⟨I,b,g,h⟩ := a
  refine ⟨I,b,fun x i => if x.1 = q then g x.2 i else 0,?_⟩
  intro x y
  by_cases u : x.1 = q <;> by_cases v : y.1 = q <;> simp [slot,u,v,h]

theorem sum_slots (f : Question l → Table A) :
    scheduled f = ∑ q, fun i j => (portion l:ℂ) * slot q (f q) i j := by
  funext i j
  rw [sum_apply,sum_apply,sum_eq_single i.1]
  · by_cases h : i.1 = j.1
    · simp [scheduled,slot,h]
    simp [scheduled,slot,h,Ne.symm h]
  · intro q _ n
    simp [slot,Ne.symm n]
  · simp

variable [Fintype A]

theorem valid [NeZero l] {f : Question l → Table A} (h : ∀ q, State (f q)) :
    State (scheduled f) := by
  constructor
  · rw [total,Fintype.sum_prod_type]
    have a (q : Question l) : ∑ i, f q i i = 1 := (h q).one
    simp only [scheduled,if_true,← mul_sum,a,mul_one,sum_const,card_univ,nsmul_eq_mul,
      portion,ofReal_inv,ofReal_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  · change Positive (scheduled f)
    rw [sum_slots]
    exact add_all _ fun q => scale_pos (slot_pos q (h q).gram) portion_pos.le

theorem uniform_labels {f : Question l → Table A} (h : ∀ q, State (f q)) :
    left (scheduled f) = commands l true true := by
  funext q w
  have e : ∑ i, f q i i = 1 := (h q).one
  by_cases g : q = w
  · simp only [left,scheduled,if_pos g,← mul_sum,e,mul_one]
    subst w
    simp [commands,tensor,withProgram,Internal.diagonal,portion_eq]
  have z : ¬(q.1 = w.1 ∧ q.2 = w.2) := fun t => g (Prod.ext t.1 t.2)
  simp only [left,scheduled,if_neg g,sum_const_zero,commands,tensor,withProgram,coin,if_true,cut]
  by_cases a : q.1 = w.1
  · have b : q.2 ≠ w.2 := fun k => z ⟨a,k⟩
    simp [Fin.ext_iff.mpr.mt b]
  simp [Fin.ext_iff.mpr.mt a]

omit [Fintype A] in
theorem stationary {L : A → ℝ} {f : Question l → Table A}
    (h : ∀ q, Invariant L (f q)) : Invariant (ignoreLabel L) (scheduled f) := by
  intro i j n
  simp only [scheduled,h i.1 i.2 j.2 n,mul_zero,ite_self]

theorem joint [Fintype O] (H K : A → ℝ) (t : ℝ) (T : Detector A O)
    (f : Question l → Table A) :
    trial T H K t (scheduled f) = included (fun q => T.output (drive H K t q (f q))) := by
  funext ⟨q,o⟩
  rw [trial,reads,branch]
  have e : drive H K t q (block (scheduled f) q) =
      fun i j => (portion l:ℂ) * drive H K t q (f q) i j := by
    funext i j
    rw [driven,entry,driven]
    ring
  rw [e,included]
  unfold Detector.output weight
  simp only [mul_assoc,← mul_sum,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

end Correlation
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
