import TorusMovingBalance
import TorusMovingKineticBase
import TorusMovingScalarPair
import TorusMovingCurv

/-! # Trace and gradient inequalities with independent reference data -/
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

def U (u : Atlas s c) (d z : Input) (f : R) :=
  reduce (g (u.core z)).b (momentum u d z) f

def size (u : Atlas s c) (d z : Input) (f : R) :=
  H1 (displacement d z) + M (U u d z f) + W (grad chart f)

theorem size_nn (u : Atlas s c) (d z : Input) (f : R) : 0 ≤ size u d z f :=
  add_nonneg (add_nonneg (first_nn _) (M_nonneg _)) (W_nonneg _)

theorem size_first (u : Atlas s c) (d z : Input) (f : R) :
    H1 (displacement d z) ≤ size u d z f :=
  (le_add_of_nonneg_right (M_nonneg _)).trans (le_add_of_nonneg_right (W_nonneg _))

theorem size_pair (u : Atlas s c) (d z : Input) (f : R) :
    M (U u d z f) + W (grad chart f) ≤ size u d z f := by
  rw [size,add_assoc]
  exact le_add_of_nonneg_left (first_nn _)

structure Small (u : Atlas s c) (d z : Input) (K ε : ℝ) : Prop where
  unit : 1 ≤ K
  zero : 0 ≤ ε
  tiny : ε ≤ 1/100000
  tune : 20000*ε ≤ Absorb.rate (4*K)
  data : Ball s u.t d
  ref : Ball s u.t z
  same : d.1 = z.1
  metric : ∀ x, Cap x ((g (u.core z)).q - delta) (1/256000)
  jet : ∀ x k, Cap x (dT chart k (g (u.core z)).b) ε
  scalar : ScalarPair u d z K ε

theorem Small.cap (h : Small u d z K ε) : ε ≤ 1/64000 := by linarith only [h.tiny]

theorem Small.trace_bound (h : Small u d z K ε)
    (hc : L (LatticeExact.center (pair (g (u.core z)).q (U u d z f))) ≤ η) :
    L (pair (g (u.core z)).q (U u d z f)) ≤
      Absorb.rate (4*K)*size u d z f + η := by
  apply (trace h.jet hc).trans
  rw [scalar_split h.data h.ref h.same,map_add]
  have hv := weak h.metric h.jet h.cap (momentum u d z) (scalarA u d z) f
  have hx := cap_H1 h.scalar.A h.scalar.dA
  have he := h.zero
  have ht := size_nn u d z f
  have hw : W (grad chart f) ≤ size u d z f :=
    (le_add_of_nonneg_left (M_nonneg _)).trans (size_pair _ _ _ _)
  have hb := hv.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
    (size_pair u d z f) (add_nonneg (M_nonneg _) (W_nonneg _)) (by positivity))
  have hm := h.scalar.mean.trans (mul_le_mul_of_nonneg_left (size_first u d z f) he)
  linarith only [abs_add_le (avg (pair (scalarA u d z) (momentum u d z))) (avg (scalarD u d z)),
    hb,hm,mul_le_mul_of_nonneg_left hw he,mul_le_mul_of_nonneg_right h.tune ht,mul_nonneg he ht]

#print axioms size_nn
#print axioms size_first
#print axioms size_pair
#print axioms Small.cap
#print axioms Small.trace_bound

end ADM.Quantum.Motion.Moving
