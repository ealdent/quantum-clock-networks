import Formal.ClockOverlapIsolation

/-! A balanced partition of the aligned weights gives a sharper
bound on the gap. Flipping the signs on one side produces an
orthogonal witness with exactly the same compressed energy. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open MatrixTest Finset Classical ComplexConjugate
variable [NeZero m] {A : Op (Line n m)} {f : WaveOn n m} {δ W : ℝ}

def marked (f : WaveOn n m) (d : Line n m → Bool) :=
  fun s => sign (d s) * kept f s

theorem sign_weight (f : WaveOn n m) (d : Line n m → Bool) (s : Line n m) :
    Complex.normSq (marked f d s) = Complex.normSq (kept f s) := by
  simp [marked]

theorem sign_energy (k : Sparse A) (f : WaveOn n m) (d : Line n m → Bool) :
    value A (marked f d) = value A (kept f) := by
  have t : Supported (marked f d) :=
    fun s u => by rw [marked,restrict_ok _ _ u,mul_zero]
  exact congrArg Complex.re (invisible k t (restrict_ok f) (sign_weight f d))

def imbalance (f : WaveOn n m) (d : Line n m → Bool) :=
  ∑ s, if d s then -Complex.normSq (kept f s) else Complex.normSq (kept f s)

theorem sign_overlap (f : WaveOn n m) (d : Line n m → Bool) :
    Law.inner f (marked f d) = (imbalance f d : ℂ) := by
  rw [Law.inner,imbalance,Complex.ofReal_sum]
  apply sum_congr rfl
  intro s _
  by_cases a : Valid s <;> cases e : d s <;>
    simp [marked,kept,a,e,Complex.normSq_eq_conj_mul_self]

theorem bias_bound (k : Sparse A) (v : Band A f δ W) (d : Line n m → Bool) :
    δ * (accepted f - imbalance f d ^ 2) ≤ W * (accepted f * (1-accepted f)) := by
  have a := v.lower (marked f d)
  have b := v.upper (kept f)
  have e : Law.mass (marked f d) = accepted f := by
    unfold accepted Law.mass
    exact sum_congr rfl fun s _ => sign_weight _ _ _
  rw [sign_energy k,e,sign_overlap,Complex.normSq_ofReal] at a
  rw [overlap,Complex.normSq_ofReal] at b
  unfold accepted at *
  linarith only [a,b]

theorem balanced (k : Sparse A) (v : Band A f δ W) (pos : 0 < accepted f)
    {d : Line n m → Bool} (even : imbalance f d = 0) :
    δ ≤ W * (1-accepted f) := by
  have p := bias_bound k v d
  rw [even,zero_pow (by decide : 2 ≠ 0),sub_zero] at p
  exact (mul_le_mul_iff_left₀ pos).mp (by linarith only [p])

end ClockNetwork.Overlap.Stack
