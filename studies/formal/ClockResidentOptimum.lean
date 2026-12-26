import Formal.ClockResidentLikelihood

/-! Exact decision problem for an arbitrary external register. A win
may specify any relation between two legal masks. The witness need
not be a copy of a lamp or a register in the original device. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R]
variable (win : Task n) (F : State n R) (predict : R → Legal n)

def success := ∑ r, ∑ w : Word n,
  if win w.1 (predict r) then Complex.normSq (F w r) else 0
def best (s : Mask n) := univ.sup (tally win s)
def optimum := ∑ s, best win s

theorem total (c : Checks F) : (∑ r, ∑ w, Complex.normSq (F w r)) = (2*n*2^n:ℝ) := by
  rw [sum_comm]
  change ∑ w, Law.mass (F w) = _
  simp [c.uniform,count]

theorem condition (h : 2 ≤ n) (c : Checks F) (r : R) :
    (∑ w : Word n, if win w.1 (predict r) then Complex.normSq (F w r) else 0) =
      ∑ s, (tally win s (predict r):ℝ) * Complex.normSq (F (full,s) r) := by
  simp only [← group,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [factor h c w]
  cases win w.1 (predict r) <;> simp [ite_mul]

theorem limit (h : 2 ≤ n) (c : Checks F) : success win F predict ≤ optimum win := by
  simp only [success,condition win F predict h c,optimum,Nat.cast_sum]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  calc
    _ ≤ ∑ r, (best win s:ℝ) * Complex.normSq (F (full,s) r) := by
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      exact_mod_cast le_sup (f := tally win s) (mem_univ (predict r))
    _ = _ := by
      rw [← mul_sum,show (∑ r, Complex.normSq (F (full,s) r)) = 1 from c.uniform _,mul_one]

theorem attain (h : 2 ≤ n) :
    ∃ p : Mask n → Legal n, success win marks p = optimum win := by
  have max (s : Mask n) : ∃ b, best win s = tally win s b := by
    obtain ⟨b,_,e⟩ := exists_mem_eq_sup univ ⟨full,mem_univ _⟩ (tally win s)
    exact ⟨b,e⟩
  choose p hp using max
  refine ⟨p,?_⟩
  simp only [success,condition win marks p h marked,optimum,Nat.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  simp [marks,all,apply_ite Complex.normSq,hp]

end ClockNetwork.Resident.Ring.Label
