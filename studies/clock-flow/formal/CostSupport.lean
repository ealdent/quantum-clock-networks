import ClockFlow.CostWord

/-! Full-space action and transition amplitudes in the ground basis. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexConjugate
variable {n : ℕ}

theorem site_vector (k : Fin n) (M : Qubit) (v : Fin (2^n) → ℂ) (i : Fin (2^n)) :
    (onSite k M *ᵥ v) i =
      encode M (splitBit k i).1 (splitBit k i).1 * v i +
      encode M (splitBit k i).1 (!(splitBit k i).1) * v (bitMate k i) := by
  rw [onSite,localOp,add_mulVec,← mulVec_mulVec]
  simp only [Pi.add_apply,mulVec,dotProduct,diagonalLocal,Xbit_apply,ite_mul,
    zero_mul,one_mul,sum_ite_eq,mem_univ,if_true]
  cases (splitBit k i).1 <;> simp

theorem word_action (k : Fin n) (M : Qubit) (s : Register n) (i : Fin (2^n)) :
    (onSite k M *ᵥ word s) i =
      M false (s k) * word (Function.update s k false) i +
      M true (s k) * word (Function.update s k true) i := by
  rw [site_vector,word_at s k i,word_flip,word_update,word_update]
  cases (splitBit k i).1 <;> cases s k <;>
    simp [encode,signMatrix,mul_apply] <;> ring

def entry (U : Op (2^n)) (t s : Register n) :=
  ∑ i, conj (word t i) * (U *ᵥ word s) i

theorem site_entry (k : Fin n) (M : Qubit) (t s : Register n) :
    entry (onSite k M) t s =
    if t = Function.update s k (t k) then M (t k) (s k)*(2:ℂ)^n else 0 := by
  unfold entry
  simp only [word_action,mul_add,sum_add_distrib]
  have f (b : Bool) :
      (∑ i, conj (word t i)*(M b (s k)*word (Function.update s k b) i)) =
        M b (s k)*(if t=Function.update s k b then (2:ℂ)^n else 0) := by
    rw [← word_dual,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [f,f]
  cases v : t k
  · have u : t ≠ Function.update s k true := by
      intro g
      have w := congrFun g k
      simp [v] at w
    simp [u,mul_ite]
  have u : t ≠ Function.update s k false := by
    intro g
    have w := congrFun g k
    simp [v] at w
  simp [u,mul_ite]

def Keeps (s t : Register n) := ∀ k, s k=true → t k=true

theorem single_site_order (k : Fin n) (M : Qubit) (s t : Register n)
    (h : Preserves (onSite k M)) (g : entry (onSite k M) t s ≠ 0) :
    Keeps s t ∧ t = Function.update s k (t k) := by
  rw [local_preserves] at h
  rw [site_entry] at g
  split_ifs at g with w
  · refine ⟨?_,w⟩
    intro j q
    by_cases e : j=k
    · subst j
      cases a : t k
      · simp [q,a,h] at g
      rfl
    exact (congrFun w j).trans ((Function.update_of_ne e _ _).trans q)
  contradiction

end ClockFlow.Rungs
