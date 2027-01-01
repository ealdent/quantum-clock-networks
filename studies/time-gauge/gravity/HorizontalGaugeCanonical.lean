import HorizontalGaugeRays

/-! # Pointwise obstruction for an arbitrary smooth canonical momentum

The tangent hypothesis is the mixed derivative relation between
the velocity and the leading observation matrix. It only tests
symmetric perturbations of the launch metric. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Angular Matrix
namespace Canonical


def volumeVelocity (l : ℝ) (C X : Table) (s : ℝ) :=
  -lambda l X s * tr C X s / 4

def entryVelocity (l : ℝ) (C P X : Table) (s : ℝ) :=
  lambda l X s * (p C P X s - tr C X s / 2)

theorem volume_differential (l : ℝ) (C X : Table) :
    HasDerivAt (volumeVelocity l C X) (dy l C * X).trace 0 := by
  have hh := (((lambda_rate X l).neg).mul (tr_rate X C)).div_const 4
  convert hh using 1
  simp only [dy,smul_mul_assoc,sub_mul,one_mul,trace_smul,trace_sub,smul_eq_mul,
    tr,Pi.neg_apply,lambda,ray_zero,det_one,Real.sqrt_one,div_one]
  ring

theorem entry_differential (l : ℝ) (C P X : Table) (hp : Direction P) :
    HasDerivAt (entryVelocity l C P X) (df l C P * X).trace 0 := by
  have hh := (lambda_rate X l).mul ((p_rate X C P hp).sub ((tr_rate X C).div_const 2))
  convert hh using 1
  simp only [df,smul_mul_assoc,sub_mul,one_mul,trace_smul,trace_sub,smul_eq_mul,
    tr,Pi.sub_apply,lambda,p,ray_zero,det_one,Real.sqrt_one,div_one,mul_one,hp.one]
  ring

def sym (X : Table) := (1/2:ℝ) • (X+Xᵀ)

theorem sym_contract {C : Table} (hs : Cᵀ = C) (X : Table) :
    (C * sym X).trace = (C*X).trace := by
  have h : (C*Xᵀ).trace = (C*X).trace := by
    simpa only [hs] using trace_transpose_mul C X
  rw [sym,mul_smul_comm,mul_add,trace_smul,trace_add,h,smul_eq_mul]
  ring

def Tangent (Y : ℝ → Table) (f : Table → ℝ → ℝ) : Prop :=
  ∀ X, HasDerivAt (fun t => (Y t * X).trace) (deriv (f (sym X)) 0) 0

theorem Tangent.rate {Y : ℝ → Table} {f : Table → ℝ → ℝ} {A : Table}
    (h : Tangent Y f) (ha : Aᵀ = A) (hd : ∀ X, HasDerivAt (f X) (A*X).trace 0) :
    Rate Y A := by
  intro i j
  have ht := h (single j i 1)
  rw [(hd _).deriv,sym_contract ha] at ht
  simpa only [trace_mul_single,MulOpposite.op_one,one_smul] using ht

variable {l : ℝ} {C : Table} {Y : ℝ → Table}

theorem volume_tangent (hs : Cᵀ = C) (hy : Tangent Y (volumeVelocity l C)) :
    Rate Y (dy l C) := by
  apply hy.rate _ (volume_differential l C)
  simp [dy,hs]

theorem entry_tangent {F : ℝ → Table} {P : Table} (hs : Cᵀ = C)
    (hp : Direction P) (hf : Tangent F (entryVelocity l C P)) :
    Rate F (df l C P) := by
  apply hf.rate _ (fun X => entry_differential l C P X hp)
  simp [df,hs,hp.symmetric,add_comm]

theorem forced_zero (hs : Cᵀ = C) (hy : Tangent Y (volumeVelocity l C)) (hy0 : Y 0 = 1)
    (probes : ∀ w : V, w ⬝ᵥ w ≠ 0 → ∃ (F : ℝ → Table) (τ : ℕ → ℝ),
      Tangent F (entryVelocity l C (axis w)) ∧ F 0 = (2:ℝ) • axis w ∧
      Tendsto τ atTop (𝓝[≠] 0) ∧ ∀ n, Compatible Y F (τ n)) : l • C = 0 := by
  apply canonical_zero hs (volume_tangent hs hy) hy0
  intro w hw
  obtain ⟨F,τ,hf,hf0,ht,hc⟩ := probes w hw
  exact ⟨F,τ,entry_tangent hs (axis_is_direction w hw) hf,hf0,ht,hc⟩

#print axioms volume_differential
#print axioms entry_differential
#print axioms forced_zero
end Canonical
end ADM.MovingGauge.Horizontal
