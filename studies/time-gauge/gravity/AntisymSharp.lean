import AntisymResult

/-! # Sharpness of the raw commutator and the undilated identity -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem leading_exists (z : Q) :
    ∃ s f a, region.calculus.value z (leading 1 s f (1*a)) ≠ 0 := by
  by_contra! h
  obtain ⟨s,f,a,hne⟩ := nonzero_read z
  have h' (f a : R) : region.calculus.value z (leading 1 s f a) = 0 := by
    simpa only [one_mul] using h s f a
  apply hne
  rw [← read_probe,← first_polarization,read_sub,map_sub]
  exact sub_eq_zero.mpr ((h' f a).trans (h' 1 (a*f)).symm)

/-- At every configuration a single uncalibrated commutator has a nonzero
leading coefficient, independently of the interaction or cosmological term. -/
theorem sharp_cross (z : Q) :
    ∃ s f a, ∃ y : ℂ, y ≠ 0 ∧ ∀ u Λ,
      Tendsto (fun t => ex (4/3*t) * (cross (scaled t u Λ) 1 s f 1 a seed).val z)
        atTop (𝓝 y) := by
  obtain ⟨s,f,a,h⟩ := leading_exists z
  refine ⟨s,f,a,(out (leading 1 s f (1*a)) seed).val z,?_,
    fun u Λ => cross_limit u Λ 1 s f 1 a seed z⟩
  simp only [out,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,mult_apply,seed_apply,mul_one]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr h)

theorem scaled_zero (u : Interaction) (Λ : ℝ) : scaled 0 u Λ = Half.halfH u Λ := by
  have e : pre 0 = 1 := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext z
    rw [pre_at,path_zero]
    rfl
  funext r
  rw [scaled,conj,neg_zero,e,one_mul,mul_one,ex_zero,one_smul]

theorem calibrated_base (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    calibrated (Half.halfH u Λ) r s f n a = mult (metricProbe r s f (n*a)) := by
  simpa only [scaled_zero,mul_zero,ex_zero,one_smul] using calibrated_eq 0 u Λ r s f n a

#print axioms leading_exists
#print axioms sharp_cross
#print axioms scaled_zero
#print axioms calibrated_base
end ADM.Quantum.Response.Antisym
