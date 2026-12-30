import ModularTime.Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Equal dates on a grid. Orthogonality here is a consequence of
stationarity of the mean, rather than an assumption on the readout. -/
namespace ModularTime
open Finset
open scoped ComplexConjugate
noncomputable section

variable {n : ℕ}

def beat (z w : ℂ) (t : Fin n) : ℂ := (z * conj w)^t.val

theorem cancel {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem same {z : ℂ} (hz : ‖z‖ = 1) (t : Fin n) : beat z z t = 1 := by
  simp [beat, cancel hz]

theorem unitBeat {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t : Fin n) :
    beat z w t * beat w z t = 1 := by
  unfold beat
  rw [← mul_pow, show z * conj w * (w * conj z) = z * conj z * (w * conj w) by ring,
    cancel hz, cancel hw, one_mul, one_pow]

theorem vanish_iff {z w : ℂ} (hn : 0 < n) (hw : ‖w‖ = 1) :
    (∑ t : Fin n, beat z w t) = 0 ↔ z^n = w^n ∧ z ≠ w := by
  have g : (∑ t : Fin n, beat z w t) * (z * conj w - 1) =
      (z * conj w)^n - 1 := by
    unfold beat
    rw [Fin.sum_univ_eq_sum_range (fun i => (z * conj w)^i), geom_sum_mul]
  have eq (v : ℂ) (h : v * conj w = 1) : v = w := by
    calc
      v = v * (w * conj w) := by rw [cancel hw, mul_one]
      _ = w * (v * conj w) := by ring
      _ = _ := by rw [h, mul_one]
  constructor
  · intro h
    rw [h, zero_mul] at g
    have k := sub_eq_zero.mp g.symm
    constructor
    · calc
        z^n = z^n * (w * conj w)^n := by rw [cancel hw, one_pow, mul_one]
        _ = w^n * (z * conj w)^n := by rw [mul_pow, mul_pow]; ring
        _ = _ := by rw [k, mul_one]
    · rintro rfl
      have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      exact hn' (by simpa [same hw] using h)
  · rintro ⟨h, ne⟩
    rw [mul_pow, h, ← mul_pow, cancel hw, one_pow, sub_self] at g
    exact (mul_eq_zero.mp g).resolve_right (fun t => ne (eq _ (sub_eq_zero.mp t)))

/-- A nonzero off-diagonal element survives the mean constraint only
between distinct phases in a single n-step class. -/
theorem resonance {z w x : ℂ} (hn : 0 < n) (hw : ‖w‖ = 1) (hx : x ≠ 0)
    (h : (∑ t : Fin n, beat z w t * x) = 0) : z^n = w^n ∧ z ≠ w := by
  rw [← sum_mul] at h
  exact (vanish_iff hn hw).mp ((mul_eq_zero.mp h).resolve_right hx)

structure Frame (z : Fin n → ℂ) : Prop where
  unit : ∀ j, ‖z j‖ = 1
  period : ∀ i j, (z i)^n = (z j)^n
  distinct : Function.Injective z

theorem Frame.orthogonal {z : Fin n → ℂ} (f : Frame z) (i j : Fin n) :
    ∑ t : Fin n, beat (z i) (z j) t = if i = j then (n:ℂ) else 0 := by
  split
  · subst j
    simp [same (f.unit i)]
  · next h =>
    exact (vanish_iff (Nat.zero_lt_of_lt i.isLt) (f.unit j)).mpr
      ⟨f.period i j, fun e => h (f.distinct e)⟩

end
end ModularTime
