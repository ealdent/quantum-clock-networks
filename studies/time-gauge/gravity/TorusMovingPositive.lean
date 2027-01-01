import TorusMovingLower

/-! # Positive relative energy with no condition on charge -/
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

theorem Lower.balance (h : Lower b d z K ε) (hy : 0 < η) (hf : avg f = 0)
    (hc : L (LatticeExact.center (pair (g (u.core z)).q (U u d z f))) ≤ η) :
    (H1 (displacement d z)^2 + M (U u d z f)^2 + η^2)/128 + shearGap d z/2 ≤
      corrected b d z + 3*η^2 :=
  Absorb.balance (by linarith only [h.unit] : 0 ≤ 4*K) (first_nn _) (M_nonneg _)
    (W_nonneg _) hy.le rfl (h.toSmall.gradient_bound hf hc) (L_nonneg _)
    (h.toSmall.trace_bound hc) (h.estimate f)

theorem Lower.positive (h : Lower b d z K ε) :
    H1 (displacement d z)^2/128 + shearGap d z/2 ≤ corrected b d z := by
  have hv : H1 (displacement d z)^2/128 + shearGap d z/2 ≤
      corrected b d z + 3*(0:ℝ)^2 := by
    apply absorb_zero_limit (F:=fun r => corrected b d z + 3*r^2) (by fun_prop)
    intro r hr
    obtain ⟨f,hf,hc⟩ := Moving.choose h.metric (momentum u d z) hr
    linarith only [h.balance hr hf hc,sq_nonneg (M (U u d z f)),sq_nonneg r]
  simpa using hv

theorem Lower.nonneg (h : Lower b d z K ε) : 0 ≤ corrected b d z := by
  linarith only [h.positive,gap_nonneg d z,sq_nonneg (H1 (displacement d z))]

def price (K : ℝ) := 32 * sqrt (Absorb.cost (4*K))

theorem Lower.size_le (h : Lower b d z K ε) (hy : 0 < η) (hf : avg f = 0)
    (hc : L (LatticeExact.center (pair (g (u.core z)).q (U u d z f))) ≤ η) :
    size u d z f ≤ price K * (sqrt (corrected b d z) + η) := by
  have hk : 0 ≤ 4*K := by linarith only [h.unit]
  have ha := zero_le_one.trans (Absorb.cost_one hk)
  have ht := h.nonneg
  have h₁ := Absorb.prelim hk (first_nn (displacement d z)) (M_nonneg (U u d z f))
    (W_nonneg (grad chart f)) hy.le rfl (h.toSmall.gradient_bound hf hc)
  unfold price
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt ha]
  apply h₁.trans
  rw [mul_comm ((32:ℝ)^2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  nlinarith only [h.balance hy hf hc,gap_nonneg d z,ht,Real.sq_sqrt ht,
    mul_nonneg (Real.sqrt_nonneg (corrected b d z)) hy.le,sq_nonneg η]

#print axioms Lower.balance
#print axioms Lower.positive
#print axioms Lower.nonneg
#print axioms Lower.size_le

end ADM.Quantum.Motion.Moving
