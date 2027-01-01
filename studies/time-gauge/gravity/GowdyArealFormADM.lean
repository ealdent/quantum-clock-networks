import GowdyArealFormBase
import ADMBridge

/-!
# Check the canonical normalization against the Einstein kinetic map

This is a pointwise identity. The kinetic map uses no spatial derivatives,
so the choice of chart in the pointwise specialization is immaterial.
-/
noncomputable section
namespace ADM.Gowdy.ArealForm
open Real Finset
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

def velocity (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => dt (AxialScale.metric L φ γ i.succ j.succ) p

variable {L : ℝ} {φ γ : Field} {p : ℝ × ℝ}

theorem velocity_eq (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) (i j : I) :
    velocity L φ γ p i j = if i = j then q L φ γ p i * rate L φ γ p i else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,rate,mul_div_cancel₀ _ (q_pos hL φ γ hp i).ne']
    rfl
  rw [velocity,AxialScale.diagonal_metric _ _ _ _ _ (mt Fin.succ_inj.mp hij),dt_zero,if_neg hij]

theorem velocity_deriv (L : ℝ) (hφ : Regular φ) (hγ : Regular γ) (hp : 0 < p.1) (i j : I) :
    HasDerivAt (fun t => spatial L φ γ (t,p.2) i j) (velocity L φ γ p i j) p.1 := by
  by_cases hij : i = j
  · subst j
    have h := spatial_t L hφ hγ hp i
    change HasDerivAt _ (deriv (fun t => spatial L φ γ (t,p.2) i i) p.1) p.1
    rw [h.deriv]
    exact h
  simp only [spatial,velocity,AxialScale.diagonal_metric _ _ _ _ _ (mt Fin.succ_inj.mp hij),dt_zero]
  exact hasDerivAt_const _ _

theorem momentum_sym (ε L : ℝ) (φ γ : Field) (p : ℝ × ℝ) :
    Sym (momentum ε L φ γ p) := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [momentum,momentum,if_neg h,if_neg (Ne.symm h)]

theorem momentum_pair (ε L : ℝ) (φ γ : Field) (p : ℝ × ℝ) (A : Tensor ℝ) :
    pair (momentum ε L φ γ p) A =
      ∑ i, mixed ε L φ γ p i * A i i / q L φ γ p i := by
  simp only [pair,momentum,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  exact sum_congr rfl fun _ _ => by ring

theorem momentum_trace (ε : ℝ) (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    pair (spatial L φ γ p) (momentum ε L φ γ p) = ∑ i, mixed ε L φ γ p i := by
  rw [pair_comm,momentum_pair]
  refine sum_congr rfl (fun i _ => ?_)
  change mixed ε L φ γ p i * q L φ γ p i / q L φ γ p i = _
  rw [mul_div_cancel_right₀ _ (q_pos hL φ γ hp i).ne']

theorem momentum_lowered (ε : ℝ) (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) (i j : I) :
    both (spatial L φ γ p) (momentum ε L φ γ p) i j =
      if i = j then q L φ γ p i * mixed ε L φ γ p i else 0 := by
  simp only [both,spatial_eq,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,momentum]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,mul_div_cancel₀ _ (q_pos hL φ γ hp i).ne']
  · simp only [if_neg hij,mul_zero]

private theorem trace_identity (ε L : ℝ) (φ γ : Field) (p : ℝ × ℝ) :
    (∑ i, mixed ε L φ γ p i) =
      -(volume L φ γ p * ε / lapse L φ γ p) * (∑ i, rate L φ γ p i) := by
  simp only [mixed,Fin.sum_univ_three]
  ring

/-- Inverting the trace reversal gives precisely the ADM metric velocity. -/
theorem kinetic_rate (ε : ℝ) (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    let Q := spatial L φ γ p
    let P := momentum ε L φ γ p
    (2 * lapse L φ γ p / volume L φ γ p) •
      (both Q P - (half ℝ * pair Q P) • Q) = ε • velocity L φ γ p := by
  intro Q P
  funext i j
  simp only [Q,P,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,momentum_lowered ε hL φ γ hp,
    momentum_trace ε hL φ γ hp,trace_identity,velocity_eq hL φ γ hp,spatial_eq]
  by_cases h : i = j
  · rw [if_pos h,if_pos h,if_pos h,show half ℝ = 1/2 from rfl,mixed]
    have hv := volume_pos hL φ γ hp
    have hn := lapse_pos hL φ γ hp
    field_simp
    ring
  simp only [if_neg h,mul_zero,sub_zero]

/-- Only q and its reciprocal volume enter the pointwise kinetic map. -/
def pointMetric (C : Chart ℝ) (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) : Metric C :=
  fromMetric C (spatial L φ γ p) (volume L φ γ p) (volume L φ γ p)⁻¹
    (spatial_sym L φ γ p) (by rw [← sq,volume,sq_sqrt (det_pos hL φ γ hp).le])
    (mul_inv_cancel₀ (volume_pos hL φ γ hp).ne')

/-- The existing kinetic map returns half the configuration rate. -/
theorem kineticMap_eq (C : Chart ℝ) (ε : ℝ) (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    (2:ℝ) • ((pointMetric C hL φ γ hp).kineticMap (lapse L φ γ p)
      (momentum ε L φ γ p) 0).1 = ε • velocity L φ γ p := by
  rw [← kinetic_rate ε hL φ γ hp]
  simp only [Metric.kineticMap,pointMetric,fromMetric,smul_smul,div_eq_mul_inv,mul_assoc]

#print axioms velocity
#print axioms velocity_eq
#print axioms velocity_deriv
#print axioms momentum_sym
#print axioms momentum_pair
#print axioms momentum_trace
#print axioms momentum_lowered
#print axioms kinetic_rate
#print axioms pointMetric
#print axioms kineticMap_eq

end ADM.Gowdy.ArealForm
