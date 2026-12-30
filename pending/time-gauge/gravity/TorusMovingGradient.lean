import TorusMovingSmall

/-! # The trace-gradient estimate for a general moving pair -/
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

theorem Small.gradient_bound (h : Small u d z K ε) (hf : avg f = 0)
    (hc : L (LatticeExact.center (pair (g (u.core z)).q (U u d z f))) ≤ η) :
    W (grad chart f) ≤ 4*K*H1 (displacement d z) + size u d z f/2 + 2*η := by
  have hk := zero_le_one.trans h.unit
  have hg := W_nonneg (grad chart f)
  have he := h.zero
  have ht := size_nn u d z f
  have hx := first_nn (displacement d z)
  have hr : 0 ≤ 20412*ε * size u d z f + 2*K*H1 (displacement d z) := by positivity
  refine le_trans (Moving.gradient_bound h.metric h.jet h.cap hf hc hr ?_) ?_
  swap
  · linarith only [mul_le_mul_of_nonneg_right h.tiny ht,ht]
  rw [scalar_split h.data h.ref h.same,mul_add,← scale_pair,map_add]
  have hv := weak h.metric h.jet h.cap (momentum u d z) (f • scalarA u d z) f
  have hc' := cap_H1_mean_free h.scalar.A h.scalar.dA hf
  have hb := hv.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num))
    (size_pair u d z f) (add_nonneg (M_nonneg _) (W_nonneg _)) (by positivity))
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gauge_poincare hf) hk) hx
  linarith only [abs_add_le (avg (pair (f • scalarA u d z) (momentum u d z)))
    (avg (f * scalarD u d z)),hb,hp,h.scalar.weak f]

#print axioms Small.gradient_bound

end ADM.Quantum.Motion.Moving
