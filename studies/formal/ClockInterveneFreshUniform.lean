import Formal.ClockInterveneFreshDeferred

/-! A classically uniform register gives uniform measurement records. On the complete honest law, the two new memories supply independent uniform extra labels. -/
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
variable {I J D L : Type}
theorem mixed (i j : Question m) :
    commands m true true i j = (portion m:ℂ) * diagOne i j := by
  by_cases a : i = j
  · subst j
    simp [commands,tensor,withProgram,diagonal,portion_eq,diagOne]
  have n : ¬ (i.1 = j.1 ∧ i.2 = j.2) := fun h => a (Prod.ext h.1 h.2)
  by_cases e : i.1 = j.1
  · have w : i.2 ≠ j.2 := fun b => n ⟨e,b⟩
    simp [commands,tensor,withProgram,diagOne,coin,cut,a,Fin.ext_iff.mpr.mt w]
  simp [commands,tensor,withProgram,diagOne,coin,cut,a,Fin.ext_iff.mpr.mt e]

theorem independent_records [NeZero m] (b k : Question m) (ρ : Table A) :
    right (part b (prepare m true true ρ) k) = fun x y => (portion m:ℂ) * ρ x y := by
  funext x y
  have z (i q : Question m) := label (joined m) i i q (k-b)
  simp only [joint_pair] at z
  simp only [right,part_entry,prepare,tensor,withProgram,mixed,diagOne,mul_ite,mul_one,
    mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,z]
  rw [sum_comm]
  have h := (joint_basis m).rows (k-b) (k-b)
  rw [show diagOne (k-b) (k-b) = 1 by simp [diagOne]] at h
  simp only [← mul_sum,← sum_mul,h,one_mul,mul_one]

variable [Fintype A] [Fintype O] (T : Detector A O) (H K : A → ℝ) (t : ℝ)

theorem scaled (s : ℝ) (R : Table (Question m × A)) (z : Question m × O) :
    trial T H K t (fun x y => (s:ℂ) * R x y) z =
      s * trial T H K t R z := by
  simp only [trial,Detector.output,weight,applyGate,Pulse.kick]
  have e (v w a : ℂ) : v * ((s:ℂ) * w) * a = (s:ℂ) * (v * w * a) := by ring
  simp only [e,← mul_sum,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem clean_records [NeZero m] (b k : Question m) (z : Question m × O) (ρ : Table A) :
    record T H K t (written b (prepare m true true ρ)) (k,z) =
      portion m * trial T H K t (prepare m true true ρ) z := by
  obtain ⟨q,o⟩ := z
  rw [deferred,independent_records,Internal.law _ _ _ _ (fresh _ _ _ _)]
  congr 1
  unfold Detector.output weight
  have e (v w a : ℂ) : v * ((portion m:ℂ) * w) * a = (portion m:ℂ) * (v * w * a) := by ring
  simp only [driven,e,← mul_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
