import TorusMovingPositive

/-! # Uniform norm and coordinate estimates for the Bregman cost -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

variable {b : Gauge u}

theorem price_nn (K : ℝ) : 0 ≤ price K := by unfold price; positivity

theorem Lower.weak (h : Lower b d z K ε) (F : Tensor R) :
    |avg (pair F (momentum u d z))| ≤
      (16+324*price K)*H1 F*sqrt (corrected b d z) := by
  suffices hh : |avg (pair F (momentum u d z))| ≤
      (16+324*price K)*H1 F*(sqrt (corrected b d z) + 0) by simpa only [add_zero] using hh
  apply absorb_zero_limit (F:=fun y => (16+324*price K)*H1 F*(sqrt (corrected b d z)+y))
    (by fun_prop)
  intro y hy
  obtain ⟨f,hf,hc⟩ := Moving.choose h.metric (momentum u d z) hy
  have hp := first_nn F
  refine (Moving.weak h.metric h.jet h.toSmall.cap _ F f).trans
    ((mul_le_mul_of_nonneg_left ((size_pair u d z f).trans
      (h.size_le hy hf hc)) (by positivity : 0 ≤ 324*H1 F)).trans ?_)
  linarith only [mul_nonneg hp (add_nonneg (Real.sqrt_nonneg (corrected b d z)) hy.le)]

theorem Lower.control (h : Lower b d z K ε) (he : energy u d z = corrected b d z) :
    Control u d z (16+324*price K) := by
  have hp := price_nn K
  constructor
  · rw [he]
    exact h.nonneg
  · rw [he]
    linarith only [h.positive,sq_nonneg (H1 (displacement d z)),h.nonneg,mul_nonneg hp h.nonneg]
  · rw [he]
    apply le_trans (b:=16 * sqrt (corrected b d z)) _ (mul_le_mul_of_nonneg_right
      (by linarith only [hp]) (Real.sqrt_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt h.nonneg]
    linarith only [h.positive,gap_nonneg d z,h.nonneg]
  · intro F
    rw [he]
    exact h.weak _
  · intro y hy
    obtain ⟨f,hf,hc⟩ := Moving.choose h.metric (momentum u d z) hy
    refine ⟨f,hf,hc,?_⟩
    rw [he]
    exact ((size_pair u d z f).trans (h.size_le hy hf hc)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity))

#print axioms price_nn
#print axioms Lower.weak
#print axioms Lower.control

end ADM.Quantum.Motion.Moving
