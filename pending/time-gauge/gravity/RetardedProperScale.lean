import RetardedProper

/-! # Exact homogeneity of the proper-lapse response

The proper lapses supply three powers of the square root of the
volume density. Only the curvature and scalar gradient are suppressed.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Weight

theorem scaled_piece (z : Q) (t : ℝ) (f k : R) (A : R → L) (d : ℝ)
    (he : ∀ s, Eigen (A s) d) (hm : ∀ (m : ℝ) (s : R), A (m • s) = m • A s) :
    region.calculus.value (rescale (4/3*t) z)
        (piece (sigma (rescale (4/3*t) z)) f k (A (sigma (rescale (4/3*t) z)))) =
      Real.exp ((d-3/4)*(4/3*t)) *
        region.calculus.value z (piece (sigma z) f k (A (sigma z))) := by
  have h := finite_weight (4/3*t) z (piece_weight (sigma z) f k (he (sigma z)))
  rw [ofLabel_eval,ofLabel_eval] at h
  rw [sigma_rescale,hm,piece_smul,HJ.value_smul,h,← mul_assoc]
  have e : Real.exp t ^ 3 * Real.exp ((d-3)*(4/3*t)) = Real.exp ((d-3/4)*(4/3*t)) := by
    rw [pow_succ,pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [e]

theorem geometric_scale (z : Q) (t : ℝ) (f k : R) :
    geometric (rescale (4/3*t) z) f k = Real.exp (-4/3*t) * geometric z f k := by
  have he (s : R) : Eigen (Half.subleading s) (-1/4) := by
    have h := ((Half.pure_const s).mul Half.pure_factor).mul Half.pure_curvature
    simpa only [show (0:ℝ) + -3/4 + 1/2 = -1/4 by norm_num] using h.toEigen
  have hm (m : ℝ) (s : R) : Half.subleading (m • s) = m • Half.subleading s := by
    rw [Half.subleading,Half.subleading,Half.lapse,Half.lapse,map_smul,
      Algebra.smul_def,Algebra.smul_def]
    ring
  unfold geometric
  rw [scaled_piece z t f k _ _ he hm,show ((-1:ℝ)/4-3/4)*(4/3*t) = -4/3*t by ring]

theorem coupling_scale (u : Interaction) (z : Q) (t : ℝ) (f k : R) :
    coupling u (rescale (4/3*t) z) f k = coupling u z f k := by
  have hm (m : ℝ) (s : R) : Half.generator u (m • s) = m • Half.generator u s := by
    rw [Half.generator,Half.generator,smearedHalf,smearedHalf,map_smul,
      Algebra.smul_def,Algebra.smul_def]
    ring
  unfold coupling
  rw [scaled_piece z t f k _ _ (Half.generator_weight u) hm,sub_self,zero_mul,
    Real.exp_zero,one_mul]

def fixed (z : Q) (p : R) : Q := config (g z).q p (admissible z)
def path (z : Q) (t : ℝ) : Q := rescale (4/3*t) (fixed z (Real.exp (-t) • phi z))

theorem path_q (z : Q) (t : ℝ) : (g (path z t)).q = Real.exp (4/3*t) • (g z).q := rfl
theorem path_phi (z : Q) (t : ℝ) : phi (path z t) = Real.exp (-t) • phi z := rfl

theorem fixed_sigma (z : Q) (p : R) : sigma (fixed z p) = sigma z := by
  apply eval_ext
  intro x
  rw [sigma,sigma,read_halfDensity,read_halfDensity]
  rfl

theorem path_sigma (z : Q) (t : ℝ) : sigma (path z t) = Real.exp t • sigma z := by
  rw [path,sigma_rescale,fixed_sigma]

theorem path_channel (z : Q) (t : ℝ) :
    sigma (path z t) * phi (path z t) = sigma z * phi z := by
  rw [path_sigma,path_phi,smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,
    add_neg_cancel,Real.exp_zero,one_smul]

theorem proper_scale (u : Interaction) (Λ : ℝ) (z : Q) (t : ℝ) (f k : R) :
    proper u Λ (path z t) f k =
      ((Real.exp (-4/3*t) * geometric (fixed z (Real.exp (-t) • phi z)) f k +
        coupling (Half.effective u Λ) (fixed z (Real.exp (-t) • phi z)) f k : ℝ) : ℂ) := by
  rw [proper_eq,path,geometric_scale,coupling_scale]

#print axioms geometric_scale
#print axioms coupling_scale
#print axioms path_channel
#print axioms proper_scale
end ADM.Quantum.Retarded
