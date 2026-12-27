import Frontiers.clock_record_time.extensions.TracePair

/-! The two reports have arbitrary output column pairs X and Z, with
their work systems included. Completeness only needs to be imposed on
the two input columns tested. They may be repaired jointly with any
external register except the clock. -/
namespace BinaryRecord
open Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section

def C : Matrix B (Fin 4) ℂ :=
  let r : ℂ := (Real.sqrt 2 : ℂ)/4
  Matrix.of fun i j =>
    if j = 0 then (if i=0 then 1/2 else 0)
    else if j = 1 then (if i=1 then 1/2 else 0)
    else if j = 2 ∨ i = 0 then r else Complex.I*r

def G : Bit := !![1/2, (1-Complex.I)/8; (1+Complex.I)/8, 1/2]

set_option maxHeartbeats 580000 in
theorem calibration : C * Cᴴ = G := by
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C, G, conjTranspose_apply, mul_apply, Fin.sum_univ_four, Complex.star_def,
      show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide,
      map_ofNat] <;> ring_nf <;> rw [sq] <;> norm_num [Complex.I_sq] <;> ring

theorem hermitian : Gᴴ = G := by rw [← calibration, conjTranspose_mul, conjTranspose_conjTranspose]

theorem determinant : G.det = 7/32 := by
  norm_num [G, det_fin_two]
  linear_combination (1/64:ℂ) * Complex.I_sq

theorem purity : (G * G).trace = 9/16 := by
  norm_num [G, trace, Fin.sum_univ_two, mul_apply]
  linear_combination (-1/32:ℂ) * Complex.I_sq

variable {M : Type*} [Fintype M]

def amplitude (Y X : Pair M) := ((Y*C)ᴴ * (X*C)).trace

theorem compress (Y X : Pair M) : amplitude Y X = (Yᴴ * (X*G)).trace := by
  rw [amplitude, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, calibration]

theorem cost_per_answer (Y X : Pair M) (iso : Yᴴ * Y = 1) :
    ‖amplitude Y X‖^2 ≤ (G * (Xᴴ * X) * G).trace.re + 7/16*Real.sqrt (Xᴴ * X).det.re := by
  rw [compress]
  have h := overlap Y (X*G) iso
  rw [conjTranspose_mul, hermitian, ← Matrix.mul_assoc (G * Xᴴ), Matrix.mul_assoc G Xᴴ X] at h
  have eq : (G * (Xᴴ * X) * G).det.re = (7/32)^2 * (Xᴴ * X).det.re := by
    rw [det_mul, det_mul, determinant]
    let z := (Xᴴ * X).det
    change ((7/32:ℂ) * z * (7/32)).re = _
    rw [show (7/32:ℂ) * z * (7/32) = (((7/32:ℝ)^2 : ℝ) : ℂ) * z by push_cast; ring]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 7/32)] at h
  linarith

def Channel (X Z : Pair M) : Prop := Xᴴ * X + Zᴴ * Z = 1

def error (X Z : Pair M) : ℝ := (prob Z 0 + prob X 1)/2

theorem normalized {X Z : Pair M} (h : Channel X Z) (i : B) :
    prob X i + prob Z i = 1 := by
  have e := congrArg (fun A => (A i i).re) h
  simpa [prob] using e

theorem error_mem {X Z : Pair M} (h : Channel X Z) : error X Z ∈ Set.Icc (0:ℝ) 1 := by
  unfold error
  constructor <;> linarith [normalized h 0, normalized h 1, prob_nn X 0,
    prob_nn X 1, prob_nn Z 0, prob_nn Z 1]

theorem determinant_budget {X Z : Pair M} (h : Channel X Z) :
    Real.sqrt (Xᴴ * X).det.re + Real.sqrt (Zᴴ * Z).det.re ≤
      2*Real.sqrt (error X Z*(1-error X Z)) := by
  have a := normalized h 0
  have b := normalized h 1
  apply Repair.binary_overlap (prob Z 0) (prob X 1) _ _ (error X Z) _ (prob_nn _ _) (prob_nn _ _)
    (by linarith [prob_nn X 0]) (by linarith [prob_nn Z 1]) (by unfold error; ring)
    (Real.sq_sqrt (mul_nonneg (error_mem h).1 (sub_nonneg.mpr (error_mem h).2))) (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt (det_nn X), ← eq_sub_of_add_eq a]
    exact det_le X
  · rw [Real.sq_sqrt (det_nn Z), ← eq_sub_of_add_eq' b]
    exact det_le Z

def loss (e : ℝ) := (7:ℝ)/16 * (1-2*Real.sqrt (e*(1-e)))

/-- Upper-bound the sum of accepted branch weights. Each comparison
pair may be chosen independently after the instrument has acted. -/
theorem bound {X Z : Pair M} (h : Channel X Z) {Y W : Pair M}
    (hy : Yᴴ*Y = 1) (hw : Wᴴ*W = 1) :
    loss (error X Z) ≤ 1 - (‖amplitude Y X‖^2 + ‖amplitude W Z‖^2) := by
  have a := cost_per_answer Y X hy
  have b := cost_per_answer W Z hw
  have tr : (G * (Xᴴ * X) * G).trace.re + (G * (Zᴴ * Z) * G).trace.re = 9/16 := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.mul_add,
      show Xᴴ * X + Zᴴ * Z = 1 from h, Matrix.mul_one, purity]
    norm_num
  unfold loss
  linarith [determinant_budget h]

end
end BinaryRecord
