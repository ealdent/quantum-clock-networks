import SliceHorizonSquare

/-! # Coherent comparison on the full radiation field -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
variable {w v : Word} {θ : ℝ}

def bias (b : Bool) : ℂ := if b then 1 else -1

def output (P : Pairing θ) (w v : Word) (a : ℝ) (b : Bool) : Op :=
  (1/2:ℝ) • (w.play P + bias b • (circle a • v.play P))

def plus (w v : Word) (a θ : ℝ) := (1 + Real.cos ((w.area - v.area)*θ - a))/2

theorem contrast (z : ℝ) (b : Bool) :
    ‖circle z + bias b‖ ^ 2 = 2 + 2 * (if b then Real.cos z else -Real.cos z) := by
  cases b <;>
    simp only [circle,bias,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.neg_re,Complex.neg_im,
      Complex.one_re,Complex.one_im,Bool.false_eq_true,↓reduceIte] <;>
    nlinarith [Real.sin_sq_add_cos_sq z]

theorem Closed.matching (h : Closed w v) (P : Pairing θ) (a : ℝ) :
    w.play P = circle ((w.area-v.area)*θ-a) • (circle a • v.play P) := by
  rw [w.form,v.form,h.endA,h.endB,smul_smul,smul_smul,← circle_add,← circle_add]
  congr 2
  ring

theorem Closed.law (h : Closed w v) (P : Pairing θ) (a : ℝ) (b : Bool) (x : Space) :
    ‖output P w v a b x‖^2 = (if b then plus w v a θ else 1 - plus w v a θ) * ‖x‖^2 := by
  rw [output,h.matching P a,← _root_.add_smul (circle _) (bias b) (circle a • v.play P)]
  simp only [ContinuousLinearMap.smul_apply,norm_smul,v.norm_play,circle_norm,mul_pow,
    contrast,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  cases b <;> simp [plus] <;> ring

theorem Closed.complete (h : Closed w v) (P : Pairing θ) (a : ℝ) (x : Space) :
    ‖output P w v a true x‖^2 + ‖output P w v a false x‖^2 = ‖x‖^2 := by
  rw [h.law,h.law]
  simp
  ring
#print axioms contrast
#print axioms Closed.matching
#print axioms Closed.law
#print axioms Closed.complete

end ADM.Slice.GraphFlux.ProperNormal.Horizon
