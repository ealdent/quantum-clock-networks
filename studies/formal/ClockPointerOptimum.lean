import Formal.ClockPointerReshape

/-!
Variational answer under the original fair fields. Fix any joint
setting law before minimizing. An explicit wave attains the bound
and reproduces the original response on every supported input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle OrderBell EdgeBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real
def amplitude (P : Table) : Table := fun k l => 2 * √(P k l)

theorem fee_eq (P : Table) : cost (amplitude P) = fee P := by
  simp only [cost,fee,vary,amplitude,Fintype.sum_bool,Bool.not_true,Bool.not_false]
  ring

def excess (i : ZMod n) (v : Directions) (e : (n:ZMod q) ≠ 0)
    (r s : Ket Bool) (w : Book n q) := expense w (protocol i v) (ringLaw e) r s

variable {i : ZMod n} {v : Directions} {r s : Ket Bool} {w : Book n q}
variable (e : (n:ZMod q) ≠ 0)
include e
theorem optimal (d : steady i v fair fair r s w)
    (P : Table) (p : ∀ k l, 0 ≤ P k l) (t : ∑ k, ∑ l, P k l = 1) :
    let u := rescale (amplitude P) w
    total u = 1 ∧ settings u = P ∧ excess i v e r s u = budget P ∧
    (∀ k l a b, seen k l a b u = P k l * law (protocol i v) r s (reference n q) k l a b) ∧
    ∀ z, settings z = P → excess i v e r s u ≤ excess i v e r s z := by
  intro u
  have m (k l) : (amplitude P k l)^2 = 4 * P k l := by
    rw [amplitude,mul_pow,Real.sq_sqrt (p k l)]; ring
  have k : settings u = P := by
    funext a b
    unfold u
    rw [rescaled,m,weights e d,uniform,uniform]
    ring
  have j : excess i v e r s u = budget P := by
    unfold u excess
    obtain ⟨z,h,g,rfl⟩ := (classification _ _ _ _ _ _ e _).mp d
    rw [pay_both _ _ _ _ _ (ringLaw e) h g,fee_eq,
      show transpose (amplitude P) = amplitude (transpose P) from rfl,fee_eq,budget]
  refine ⟨by rw [split_total,k,t],k,j,?_,?_⟩
  · intro x y a b
    change weight ((amplitude P x y:ℂ) • w (x,a) (y,b)) = _
    rw [scaled,Complex.normSq_ofReal,← sq,m,
      show weight (w (x,a) (y,b)) = seen x y a b w from rfl,probabilities e d,uniform,uniform]
    ring
  intro z a
  rw [j,← a]
  exact lower ..

theorem minimum (i : ZMod n) (v : Directions) (r s : Ket Bool)
    (P : Table) (p : ∀ k l, 0 ≤ P k l) (t : ∑ k, ∑ l, P k l = 1) :
    IsLeast {c | ∃ z, total z = 1 ∧ settings z = P ∧ excess i v e r s z = c} (budget P) := by
  obtain ⟨w,d⟩ := exists_state i v fair fair r s e
  obtain ⟨a,b,h,_,z⟩ := optimal e d P p t
  refine ⟨⟨_,a,b,h⟩,?_⟩
  rintro _ ⟨u,_,k,rfl⟩
  rw [← h]
  exact z u k

end ClockNetwork.Notebook
