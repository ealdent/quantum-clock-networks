import Formal.ClockInterveneFreshTransparent

/-! An arbitrary unitary on all four neutral registers can be defeated by one stationary input. Their complete joint initial marginal can be exactly maximally mixed. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D : Type}
variable [Fintype I] [Fintype A]

def white (s : ℂ) (R : Table (I × A)) := left R = fun i j => s * diagOne i j

theorem white_act {U : Table I} (f : Frame U) {s : ℂ} {R : Table (I × A)}
    (h : white s R) : white s (act U R) := by
  funext q w
  simp only [left,act_entry]
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, s * diagOne i j * (U i q * conj (U j w)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul]
      exact congrArg (fun x => x * _) (congrFun (congrFun h i) j)
    _ = _ := by simp [diagOne,← mul_sum,f.cols,ite_mul]

theorem white_back {U : Table I} (f : Frame U) {s : ℂ} {R : Table (I × A)}
    (h : white s (act U R)) : white s R := by
  have g := white_act (inverse f) h
  rwa [invert f] at g

def panel (S : Table (Question m × Question m × A)) :=
  port (Equiv.prodAssoc (Question m) (Question m) A) S

theorem panel_white {R : Table (Question m × A)} (h : left R = commands m true true) :
    white ((portion m:ℂ) * portion m) (panel (prepare m true true R)) := by
  funext ⟨k,q⟩ ⟨l,w⟩
  have e : ∑ i, R (q,i) (w,i) = (portion m:ℂ) * diagOne q w := by
    change left R q w = _
    rw [h,mixed]
  simp only [left,panel,port,Equiv.prodAssoc_apply,prepare,tensor,withProgram,mixed,
    ← mul_sum,e]
  by_cases a : k = l <;> by_cases b : q = w <;> simp [a,b,diagOne]

open Correlation

theorem arbitrary_writer [NeZero m] (e : 2 ≤ m)
    (U : Table (Question (2*m) × Question (2*m))) (f : Frame U) :
    ∃ S : Table (Question (2*m) × Whole m), State S ∧
      Invariant (fun z => L z.2.2) S ∧
      white ((portion (2*m):ℂ) * portion (2*m)) (panel S) ∧
      ∀ (b : Question (2*m)), record (Pattern.response m) H K (Pattern.tick m) (circuit U S) =
      record (Pattern.response m) (fun x => Pattern.P x.1) (fun x => Pattern.Q x.1)
        (Pattern.tick m) (written b (prepare (2*m) true true (freshSource (Fin m)))) := by
  obtain ⟨R,s,h,a,_,_,_,_,z⟩ := six m e
  have g : Invariant (ignoreLabel L) R := by
    intro x y n
    apply h x y
    simpa only [ignoreLabel,← additive] using n
  have p : Invariant (fun v : Question (2*m) × Whole m => L v.2.2)
      (prepare (2*m) true true R) := include_coins _ _ _ g
  obtain ⟨S,r,v,j⟩ := register_onto f (prepared_state _ _ s).1 p
  refine ⟨S,r,v,white_back f ?_,?_⟩
  · have k := panel_white a
    rw [← j] at k
    exact k
  intro b
  funext ⟨k,w⟩
  rw [j,looks_uniform,clean_records,z true true]
  rfl
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
