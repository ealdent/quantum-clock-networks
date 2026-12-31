import TorusCanonicalAutonomousIdle
/-! # Record labels can be read by an ordinary projective measurement -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

open scoped Classical

variable (σ : ∀ j, A j → κ)

private def rawMask (c : κ) : Book A →ₗ[ℂ] Book A where
  toFun z := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    if σ i j = c then z i j else 0
  map_add' x y := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    simp only [PiLp.toLp_apply,PiLp.add_apply]
    split <;> simp
  map_smul' c x := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    simp only [PiLp.toLp_apply,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp

def mask (c : κ) : Book A →L[ℂ] Book A := (rawMask σ c).mkContinuous 1 (by
  intro z
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖if σ i j = c then z i j else 0‖^2 ≤ _
  split
  · exact le_rfl
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _)

theorem mask_at (c : κ) (z : Book A) (i : ι) (j : A i) :
    mask σ c z i j = if σ i j = c then z i j else 0 := rfl

theorem mask_self (c : κ) : IsSelfAdjoint (mask σ c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪mask σ c x,y⟫_ℂ = ⟪x,mask σ c y⟫_ℂ
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mask_at,mask_at]
  split
  · rfl
  rw [inner_zero_left,inner_zero_right]

theorem mask_mul (c d : κ) : mask σ c * mask σ d = if c = d then mask σ c else 0 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => PiLp.ext fun j => ?_
  rw [ContinuousLinearMap.mul_apply,mask_at,mask_at]
  by_cases h : c = d
  · rw [if_pos h,mask_at,h]
    split <;> simp_all
  rw [if_neg h,ContinuousLinearMap.zero_apply,PiLp.zero_apply,PiLp.zero_apply]
  split
  · next h₁ => exact if_neg (fun hd => h (h₁.symm.trans hd))
  rfl

variable [Fintype κ]
theorem mask_total : ∑ c, mask σ c = 1 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => PiLp.ext fun j => ?_
  let P := (PiLp.proj 2 (𝕜:=ℂ) (fun _ : A i => System) j).comp
    (PiLp.proj 2 (𝕜:=ℂ) (fun i => Bank (A i)) i)
  rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.one_apply]
  change P (∑ c, mask σ c x) = _
  rw [map_sum,Finset.sum_eq_single (σ i j)]
  · exact (mask_at σ (σ i j) x i j).trans (if_pos rfl)
  · exact fun c _ hc => (mask_at σ c x i j).trans (if_neg (Ne.symm hc))
  simp

#print axioms mask_at
#print axioms mask_self
#print axioms mask_mul
#print axioms mask_total

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
