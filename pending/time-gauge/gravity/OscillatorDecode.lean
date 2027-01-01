import OscillatorNoiseLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A uniformly stable decoder of the two periodic coordinates -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


namespace Readout

def clip (z : ℝ) := max (Real.sin (-1)) (min (Real.sin 1) z)
def decode (p : ℝ) := Real.arcsin (clip (1-2*p))

theorem interval {x : ℝ} (hx : |x| ≤ 1) :
    x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor <;> linarith [Real.two_le_pi]

theorem sine_interval {x : ℝ} (hx : |x| ≤ 1) :
    Real.sin (-1) ≤ Real.sin x ∧ Real.sin x ≤ Real.sin 1 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  exact ⟨Real.strictMonoOn_sin.monotoneOn (interval (by norm_num)) (interval hx) a,
    Real.strictMonoOn_sin.monotoneOn (interval hx) (interval (by norm_num)) b⟩

theorem clip_mem (z : ℝ) : Real.sin (-1) ≤ clip z ∧ clip z ≤ Real.sin 1 := by
  exact ⟨le_max_left _ _,max_le (sine_interval (x:=1) (by norm_num)).1 (min_le_left _ _)⟩

theorem clip_contract (z : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |clip z - Real.sin x| ≤ |z - Real.sin x| := by
  obtain ⟨a,b⟩ := sine_interval hx
  unfold clip
  rcases le_total (Real.sin 1) z with h|h
  · rw [min_eq_left h,max_eq_right (a.trans b),abs_of_nonneg (sub_nonneg.mpr b),
      abs_of_nonneg (sub_nonneg.mpr (b.trans h))]
    linarith
  · rw [min_eq_right h]
    rcases le_total (Real.sin (-1)) z with k|k
    · rw [max_eq_right k]
    · rw [max_eq_left k,abs_of_nonpos (sub_nonpos.mpr a),
        abs_of_nonpos (sub_nonpos.mpr (k.trans a))]
      linarith

theorem decode_spec (p : ℝ) :
    |decode p| ≤ 1 ∧ Real.sin (decode p) = clip (1-2*p) := by
  obtain ⟨hl,hu⟩ := clip_mem (1-2*p)
  constructor
  · have a := Real.arcsin_le_arcsin hl
    have b := Real.arcsin_le_arcsin hu
    rw [Real.arcsin_sin' (interval (x:=-1) (by norm_num))] at a
    rw [Real.arcsin_sin' (interval (x:=1) (by norm_num))] at b
    exact abs_le.mpr ⟨a,b⟩
  · exact Real.sin_arcsin ((Real.neg_one_le_sin _).trans hl) (hu.trans (Real.sin_le_one _))

private theorem bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : x ≤ y) :
    y-x ≤ 2*(Real.sin y - Real.sin x) := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨z,⟨hz,hz'⟩,e⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn (fun a _ => Real.hasDerivAt_sin a)
  have h₁ : |z| ≤ 1 :=
    abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.le,hz'.le.trans (abs_le.mp hy).2⟩
  have h₂ : 1/2 ≤ Real.cos z := by
    have hs : z^2 ≤ 1^2 := sq_le_sq.mpr (by simpa using h₁)
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z)]
  rw [e,le_div_iff₀ (sub_pos.mpr hlt)] at h₂
  linarith

theorem decode_error (p : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |decode p - x| ≤ 4 * |p - reading x| := by
  obtain ⟨hd,he⟩ := decode_spec p
  have h : |decode p - x| ≤ 2 * |Real.sin (decode p) - Real.sin x| := by
    rcases le_total x (decode p) with k|k
    · rw [abs_of_nonneg (sub_nonneg.mpr k)]
      exact (bound hx hd k).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr k),abs_sub_comm]
      exact (bound hd hx k).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [he] at h
  refine (h.trans (mul_le_mul_of_nonneg_left (clip_contract _ hx) (by norm_num))).trans_eq ?_
  rw [show 1 - 2*p - Real.sin x = (-2)*(p - reading x) by unfold reading; ring,abs_mul]
  norm_num
  ring

theorem decode_sq (p : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    (decode p-x)^2 ≤ 16 * (p-reading x)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (decode_error p hx) 2
  rwa [mul_pow,sq_abs,sq_abs,show (4:ℝ)^2 = 16 by norm_num] at h

#print axioms decode_error
#print axioms decode_sq
end Readout
end ADM.Quantum.HalfFock.Oscillator
