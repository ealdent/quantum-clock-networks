import Formal.ClockOverlapLeakage

/-! A spectral price for a coherent ground state of a local sum.
Use quadratic inequalities on all inputs as the gap and width
hypotheses. The operator is shifted to have ground energy zero. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open MatrixTest Finset Classical
variable [NeZero m] {A : Op (Line n m)} {f : WaveOn n m} {δ W r : ℝ}

structure Band (A : Op (Line n m)) (f : WaveOn n m) (δ W : ℝ) : Prop where
  symmetric : Hermitian A
  unit : Law.mass f = 1
  nonneg : 0 ≤ δ
  lower : ∀ x, δ * (Law.mass x - Complex.normSq (Law.inner f x)) ≤ value A x
  upper : ∀ x, value A x ≤ W * (Law.mass x - Complex.normSq (Law.inner f x))

def ket {V : Type} (s : V) : V → ℂ := fun i => if i = s then 1 else 0

omit [NeZero m] in
theorem basis (A : Op (Line n m)) (s : Line n m) :
    value A (ket s) = (A s s).re := by
  simp [value,form,ket,ite_mul,mul_ite]

omit [NeZero m] in
theorem cost (k : Band A f δ W) (s : Line n m) :
    δ * (1 - Complex.normSq (f s)) ≤ (A s s).re := by
  have b := k.lower (ket s)
  rw [basis] at b
  simpa [Law.mass,Law.inner,ket,mul_ite,apply_ite] using b

theorem price (k : Sparse A) (v : Band A f δ W) :
    (∑ s, Complex.normSq (kept f s) * (δ * (1 - Complex.normSq (f s)))) ≤
      W * (accepted f * (1-accepted f)) := by
  have u := v.upper (kept f)
  rw [overlap,Complex.normSq_ofReal,diagonal k] at u
  calc
    _ ≤ ∑ s, Complex.normSq (kept f s) * (A s s).re :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (cost v s) (Complex.normSq_nonneg _)
    _ ≤ _ := by
      convert u using 1
      unfold accepted
      ring

theorem isolation (k : Sparse A) (v : Band A f δ W) (pos : 0 < accepted f)
    (bound : ∀ s, Valid s → Complex.normSq (f s) ≤ r) :
    δ * (1-r) ≤ W * (1-accepted f) := by
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = ∑ s, Complex.normSq (kept f s) * (δ * (1-r)) := by rw [accepted,Law.mass,sum_mul]
    _ ≤ ∑ s, Complex.normSq (kept f s) * (δ * (1 - Complex.normSq (f s))) := by
      refine sum_le_sum fun s _ => ?_
      by_cases a : Valid s
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sub_le_sub_left (bound s a) 1) v.nonneg)
          (Complex.normSq_nonneg _)
      · simp [kept,a]
    _ ≤ _ := (price k v).trans (le_of_eq (by ring))

theorem pure_limit (k : Sparse A) (v : Band A f δ W) (p : Supported f)
    (bound : ∀ s, Valid s → Complex.normSq (f s) ≤ r) (u : r < 1) : δ = 0 := by
  have e : accepted f = 1 := by rw [accepted,full p,v.unit]
  have a := isolation k v (by rw [e]; norm_num) bound
  rw [e,sub_self,mul_zero] at a
  exact le_antisymm (nonpos_of_mul_nonpos_left a (sub_pos.mpr u)) v.nonneg

end ClockNetwork.Overlap.Stack
