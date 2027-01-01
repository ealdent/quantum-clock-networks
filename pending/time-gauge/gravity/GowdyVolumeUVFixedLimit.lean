import GowdyVolumeUVFixedKick
import GowdyVolumeUVDense

/-! # Strong limits for two-slice detector kicks

At equal real limiting coefficients the position shear is recovered.
For opposite coefficients it suffices that the effective strength converges,
even when neither coefficient has a limit.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped Topology ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {w a b h r t : ℝ} {B H R : ℕ → ℝ} {c d : ℂ}

/-- Identify the strong limit by the action of a candidate on ray labels. -/
theorem twoStep_limit
    (hc : Tendsto (fun j => newFront w a (B j) (H j)) atTop (𝓝 c))
    (hd : Tendsto (fun j => newBack w a (B j) (H j)) atTop (𝓝 d))
    (hr : Tendsto R atTop (𝓝 r))
    {V : Product.Op Oscillator}
    (hv : ∀ z : Labels, ∃ y : Labels, V (ray z) = ray y ∧
      y.val.1 = z.val.1 - Complex.I * (r:ℂ)/2 * (c * z.val.1 + d * z.val.2) * conj c ∧
      y.val.2 = z.val.2 + Complex.I * (r:ℂ)/2 * (c * z.val.1 + d * z.val.2) * conj d)
    (x : Oscillator) :
    Tendsto (fun j => twoStep w a (B j) (H j) (R j) x) atTop (𝓝 (V x)) := by
  refine ray_tendsto (A := fun j => twoStep w a (B j) (H j) (R j)) ?_ x
  intro z
  obtain ⟨y, hy, hy₁, hy₂⟩ := hv z
  choose Y hY hY₁ hY₂ using fun j => twoStep_ray w a (B j) (H j) (R j) z
  have hg := (((Complex.continuous_ofReal.tendsto _).comp hr).const_mul Complex.I).div_const 2
  have ht := hg.mul ((hc.mul_const z.val.1).add (hd.mul_const z.val.2))
  have h₁ : Tendsto (fun j => (Y j).val.1) atTop (𝓝 y.val.1) := by
    simp only [hY₁, hy₁]
    exact tendsto_const_nhds.sub (ht.mul ((Complex.continuous_conj.tendsto _).comp hc))
  have h₂ : Tendsto (fun j => (Y j).val.2) atTop (𝓝 y.val.2) := by
    simp only [hY₂, hy₂]
    exact tendsto_const_nhds.add (ht.mul ((Complex.continuous_conj.tendsto _).comp hd))
  simp only [hY, hy]
  exact tendsto_squeezed h₁ h₂ y.property

theorem twoStep_push
    (hc : Tendsto (fun j => newFront w a (B j) (H j)) atTop (𝓝 (t:ℂ)))
    (hd : Tendsto (fun j => newBack w a (B j) (H j)) atTop (𝓝 (t:ℂ)))
    (hr : Tendsto R atTop (𝓝 r)) (x : Oscillator) :
    Tendsto (fun j => twoStep w a (B j) (H j) (R j) x) atTop (𝓝 (push (r*t^2) x)) := by
  refine twoStep_limit hc hd hr (V := push (r*t^2)) ?_ x
  intro z
  refine ⟨kickLabel (r*t^2) z, push_ray _ _, ?_, ?_⟩ <;>
    simp only [kickLabel_val, kick, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.conj_ofReal] <;> ring

/-- Exact synthesis with opposite coefficients, including the zero case. -/
theorem twoStep_opp_eq (hd : newBack w a b h = -newFront w a b h) (r : ℝ) :
    twoStep w a b h r = opp (r * Complex.normSq (newFront w a b h)) := by
  apply ray_ext
  intro z
  obtain ⟨y, hy, hy₁, hy₂⟩ := twoStep_ray w a b h r z
  rw [hy, opp_ray]
  apply congrArg ray
  apply Subtype.ext
  rw [oppLabel_val]
  apply Prod.ext <;> simp only [oppKick, hy₁, hy₂, hd, map_neg,
    Complex.ofReal_mul, ← Complex.mul_conj] <;> ring

theorem twoStep_opp
    (hd : ∀ j, newBack w a (B j) (H j) = -newFront w a (B j) (H j))
    (hr : Tendsto (fun j => R j * Complex.normSq (newFront w a (B j) (H j))) atTop (𝓝 r))
    (x : Oscillator) :
    Tendsto (fun j => twoStep w a (B j) (H j) (R j) x) atTop (𝓝 (opp r x)) := by
  simp only [fun j => twoStep_opp_eq (hd j) (R j), opp_apply]
  have hq := hr.prodMk_nhds (tendsto_const_nhds (x := parity x))
  have ht := (push_joint.tendsto (r, parity x)).comp hq
  exact (parity.continuous.tendsto (push r (parity x))).comp ht

#print axioms twoStep_limit
#print axioms twoStep_push
#print axioms twoStep_opp_eq
#print axioms twoStep_opp

end ADM.Gowdy.VolumeUV.Rigidity
