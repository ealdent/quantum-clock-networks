import TorusMovingGradient

/-! # The weighted energy inequality through second order -/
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

structure Lower (b : Gauge u) (d z : Input) (K ε : ℝ) : Prop extends Small u d z K ε where
  kinetic : ∀ f : R,
    M (U u d z f)^2/8 - L (pair (g (u.core z)).q (U u d z f))^2 -
      Absorb.rate (4*K)/5 * size u d z f ^ 2 ≤ Kinetic b d z
  curvature : G (displacement d z)^2/8 -
    Absorb.rate (4*K)/5 * H1 (displacement d z)^2 ≤ -Curv.gap b d z
  test : H1 (mixed b d z) ≤ Absorb.rate (4*K)/5/324 * H1 (displacement d z)
  rest : |movingRest b d z| ≤ Absorb.rate (4*K)/5 * M (displacement d z)^2
  vector : ∀ x j, |eval x (wind b z j)| ≤ Absorb.rate (4*K)/5/K
  dvector : ∀ x i j, |eval x (chart.d i (wind b z j))| ≤ Absorb.rate (4*K)/5/K

variable {b : Gauge u}

theorem Lower.bend (h : Lower b d z K ε) (f : R) :
    |avg (pair (mixed b d z) (momentum u d z))| ≤
      Absorb.rate (4*K)/5 * size u d z f ^ 2 := by
  have hk := zero_lt_one.trans_le h.unit
  have hp := Absorb.rate_pos (by positivity : 0 ≤ 4*K)
  have ht := size_nn u d z f
  have hl := (weak h.metric h.jet h.toSmall.cap (momentum u d z) (mixed b d z) f)
  have hv : 324 * H1 (mixed b d z) ≤ Absorb.rate (4*K)/5 * size u d z f := by
    linarith only [h.test,mul_le_mul_of_nonneg_left (size_first u d z f) hp.le]
  rw [sq,← mul_assoc]
  exact hl.trans (mul_le_mul hv (size_pair u d z f)
    (add_nonneg (M_nonneg _) (W_nonneg _)) (by positivity))

theorem Lower.shift (h : Lower b d z K ε) (f : R) :
    |avg (pair (momentum u d z) (lie chart (wind b z) (displacement d z)))| ≤
      Absorb.rate (4*K)/5 * size u d z f ^ 2 := by
  have hk := zero_lt_one.trans_le h.unit
  have hh := h.scalar.shift h.same f h.vector h.dvector
  rw [mul_div_cancel₀ _ hk.ne'] at hh
  exact hh.trans_eq (by unfold size U; ring)

theorem Lower.estimate (h : Lower b d z K ε) (f : R) :
    (H1 (displacement d z)^2 + M (U u d z f)^2)/64 + shearGap d z/2 ≤
      corrected b d z + L (pair (g (u.core z)).q (U u d z f))^2 +
      Absorb.rate (4*K) * size u d z f ^ 2 := by
  have hk := zero_lt_one.trans_le h.unit
  have hp := Absorb.rate_pos (by positivity : 0 ≤ 4*K)
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (first_nn _) (size_first u d z f) 2) hp.le
  have hm : M (displacement d z) ≤ H1 (displacement d z) :=
    le_add_of_nonneg_right (G_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (M_nonneg _) (hm.trans (size_first u d z f)) 2) hp.le
  have hk' := h.kinetic f
  unfold corrected remainder
  unfold Kinetic at hk'
  linarith only [first_sq d z,gap_nonneg d z,hk',h.curvature,
    (abs_le.mp (h.bend f)).1,(abs_le.mp h.rest).1,(abs_le.mp (h.shift f)).1,
    h₁,h₂,sq_nonneg (M (U u d z f))]

#print axioms Lower.bend
#print axioms Lower.shift
#print axioms Lower.estimate

end ADM.Quantum.Motion.Moving
