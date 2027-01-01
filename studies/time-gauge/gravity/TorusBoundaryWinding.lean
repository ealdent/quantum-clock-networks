import TorusBoundaryIntegral

/-! # A continuous family with constant phase has constant real action -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

theorem exponent_locked {g : ℝ → ℂ} (hg : Continuous g)
    (he : ∀ θ, Complex.exp (g θ) = Complex.exp (g 0)) (θ : ℝ) : g θ = g 0 := by
  choose n hn using fun v => Complex.exp_eq_exp_iff_exists_int.mp (he v)
  have eq : ((↑) : ℤ → ℝ) ∘ n = fun v => ((g v).im - (g 0).im) / (2 * Real.pi) := by
    funext v
    change (n v : ℝ) = _
    rw [hn v]
    simp [Complex.mul_im,Complex.mul_re]
  have hc : Continuous n := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    rw [eq]
    exact ((Complex.continuous_im.comp hg).sub continuous_const).div_const _
  have h : n θ = n 0 :=
    isPreconnected_univ.constant hc.continuousOn (mem_univ θ) (mem_univ 0)
  exact (hn θ).trans (by rw [h]; exact (hn 0).symm)

theorem action_locked {f : ℝ → ℝ} (hf : Continuous f)
    {κ : ℝ} (hk : κ ≠ 0) {z : ℂ}
    (he : ∀ θ, z = Complex.exp (-Complex.I * (κ : ℂ) * (f θ : ℂ))) (θ : ℝ) :
    f θ = f 0 := by
  have hn : -Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk)
  exact Complex.ofReal_injective (mul_left_cancel₀ hn
    (exponent_locked (g:=fun v => -Complex.I * (κ : ℂ) * (f v : ℂ))
      (by fun_prop) (fun v => (he v).symm.trans (he 0)) θ))

#print axioms exponent_locked
#print axioms action_locked

end ADM.Quantum.TorusAtlas.Clip.Boundary
