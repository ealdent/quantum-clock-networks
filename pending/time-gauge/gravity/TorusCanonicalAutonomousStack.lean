import TorusCanonicalAutonomousPhysical
/-! # Coherent selection without reading the phase register -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι τ F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev Deck (ι F : Type) := PiLp 2 (fun _ : ι => F)

def stack (H : ι → F →L[ℂ] F) : Deck ι F →L[ℂ] Deck ι F :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => F)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => (H i).comp
      (PiLp.proj 2 (𝕜:=ℂ) (fun _ : ι => F) i)))

theorem stack_at (H : ι → F →L[ℂ] F) (x : Deck ι F) (i : ι) :
    stack H x i = H i (x i) := rfl

theorem stack_commute {H G : ι → F →L[ℂ] F} (h : ∀ i, Commute (H i) (G i)) :
    Commute (stack H) (stack G) :=
  ContinuousLinearMap.ext fun x => PiLp.ext fun i => DFunLike.congr_fun (h i).eq (x i)

theorem stack_inner (H : ι → F →L[ℂ] F) (x : Deck ι F) :
    (⟪x,stack H x⟫_ℂ).re = ∑ i, (⟪x i,H i (x i)⟫_ℂ).re := by
  rw [PiLp.inner_apply,Complex.re_sum]
  rfl

theorem stack_positive {H : ι → F →L[ℂ] F} (h : ∀ i (x : F), 0 ≤ (⟪x,H i x⟫_ℂ).re)
    (x : Deck ι F) : 0 ≤ (⟪x,stack H x⟫_ℂ).re := by
  rw [stack_inner]
  exact Finset.sum_nonneg fun i _ => h i _

theorem stack_zero (H : ι → F →L[ℂ] F) (x : Deck ι F) :
    stack H x = 0 ↔ ∀ i, H i (x i) = 0 :=
  ⟨fun h i => congrArg (fun z : Deck ι F => z i) h,fun h => PiLp.ext h⟩

theorem stack_sum [Fintype τ] (H : ι → τ → F →L[ℂ] F) :
    ∑ j, stack (fun i => H i j) = stack (fun i => ∑ j, H i j) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  let p := PiLp.proj 2 (𝕜:=ℂ) (fun _ : ι => F) i
  rw [ContinuousLinearMap.sum_apply,stack_at,ContinuousLinearMap.sum_apply]
  change p (∑ j, stack (fun i => H i j) x) = _
  rw [map_sum]
  rfl

theorem stack_self [CompleteSpace F] {H : ι → F →L[ℂ] F} (h : ∀ i, IsSelfAdjoint (H i)) :
    IsSelfAdjoint (stack H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).isSymmetric _ _

def cloud (z : ι → ℂ) (x : ι → F) : Deck ι F := WithLp.toLp 2 (fun i => z i • x i)

omit [Fintype ι] in
theorem cloud_at (z : ι → ℂ) (x : ι → F) (i : ι) : cloud z x i = z i • x i := rfl

theorem cloud_unit {z : ι → ℂ} {x : ι → F} (hz : ∑ i, ‖z i‖^2 = 1)
    (hx : ∀ i, ‖x i‖ = 1) : ‖cloud z x‖ = 1 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [cloud_at,norm_smul,hx,mul_one,hz,one_pow]

theorem cloud_zero {H : ι → F →L[ℂ] F} (z : ι → ℂ) {x : ι → F} (hx : ∀ i, H i (x i) = 0) :
    stack H (cloud z x) = 0 := by
  rw [stack_zero]
  intro i
  rw [cloud_at,map_smul,hx,smul_zero]

theorem cloud_ev (z : ι → ℂ) (x : ι → F) (H : ι → F →L[ℂ] F) :
    (⟪cloud z x,stack H (cloud z x)⟫_ℂ).re = ∑ i, ‖z i‖^2 * (⟪x i,H i (x i)⟫_ℂ).re := by
  rw [stack_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cloud_at,map_smul,inner_smul_left,inner_smul_right,←mul_assoc,Complex.conj_mul',
      ←Complex.ofReal_pow,Complex.re_ofReal_mul]

#print axioms stack_at
#print axioms stack_commute
#print axioms stack_inner
#print axioms stack_positive
#print axioms stack_zero
#print axioms stack_sum
#print axioms stack_self
#print axioms cloud_at
#print axioms cloud_unit
#print axioms cloud_zero
#print axioms cloud_ev

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
