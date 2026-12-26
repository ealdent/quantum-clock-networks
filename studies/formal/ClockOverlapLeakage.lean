import Formal.ClockOverlapEffect

/-! For an almost aligned wave the reference is a genuine
incoherent mixture of aligned lines, normalized on their support.
Every effect of sufficiently small support sees approximately this
same mixture. The faulty component can be coherent and adversarial. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open MatrixTest Classical Finset ComplexConjugate
variable [NeZero m] {f : WaveOn n m} {A : Op (Line n m)}

def kept (f : WaveOn n m) : WaveOn n m := fun s => if Valid s then f s else 0
def accepted (f : WaveOn n m) := Law.mass (kept f)

theorem restrict_ok (f : WaveOn n m) : Supported (kept f) :=
  fun _ p => if_neg p

theorem full (v : Supported f) : kept f = f := by
  funext s
  by_cases a : Valid s
  · exact if_pos a
  · rw [kept,if_neg a,v s a]

theorem overlap (f : WaveOn n m) : Law.inner f (kept f) = (accepted f : ℂ) := by
  rw [accepted,← Law.norm]
  apply sum_congr rfl
  intro s _
  by_cases a : Valid s <;> simp [kept,a]

theorem diagonal (k : Sparse A) (f : WaveOn n m) :
    value A (kept f) = ∑ s, Complex.normSq (kept f s) * (A s s).re := by
  change (mean A (kept f)).re = _
  rw [dephase k (restrict_ok f)]
  simp [Complex.re_sum]

def mixture (A : Op (Line n m)) (f : WaveOn n m) :=
  (∑ s, Complex.normSq (kept f s) * (A s s).re) / accepted f

theorem error_sq (k : Sparse A) (v : effect A) (unit : Law.mass f = 1)
    (q : 0 < accepted f) :
    (value A f - mixture A f)^2 ≤ 1-accepted f := by
  let p := accepted f
  have z : (Real.sqrt p)^2 = p := Real.sq_sqrt q.le
  have a : Law.mass (scale (Real.sqrt p) f) = p := by rw [scaled,unit,z,mul_one]
  have b : (Law.inner (scale (Real.sqrt p) f) (kept f)).re = Real.sqrt p * p := by
    rw [cross,overlap,Complex.ofReal_re]
  have r := probability_bound v a (show Law.mass (kept f) = p from rfl) b
    (add_pos_of_pos_of_nonneg q (mul_nonneg (Real.sqrt_nonneg _) q.le))
  rw [weighted,z,mul_pow,z] at r
  rw [mixture,← diagonal k]
  change (value A f - value A (kept f) / p)^2 ≤ 1-p
  have pp : 0 < p := q
  field_simp
  linarith only [r]

theorem tolerance (k : Sparse A) (v : effect A) (unit : Law.mass f = 1)
    (q : 0 < accepted f) {ε : ℝ} (err : 1-accepted f ≤ ε^2) (nonneg : 0 ≤ ε) :
    |value A f - mixture A f| ≤ ε := by
  have u := (error_sq k v unit q).trans err
  exact (sq_le_sq.mp u).trans (le_of_eq (abs_of_nonneg nonneg))

end ClockNetwork.Overlap.Stack
