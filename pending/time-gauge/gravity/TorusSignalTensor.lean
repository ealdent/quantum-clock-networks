import TorusSignalCovariance
import TorusSignalDominated

/-! # Contract the actual third derivative with the selected neutral Gaussian test -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site)
namespace Gaussian
variable (g : Fin 5) (j : Site)

def term (i k : Fin 4) (x y : ℝ) (z : Labels) :=
  kernel j z * (pulse j i z * pulse j k z) * ((shear g z).re *
    ((shear g z).re * x + (shear g z).im * y))

theorem term_int (i k : Fin 4) (x y : ℝ) :
    Integrable (term g j i k x y) (law AllMode) :=
  (((kernel_good j).mul ((pulse_good j i).mul (pulse_good j k))).mul
    ((Good.re _).mul (((Good.re _).mul (Good.const x)).add ((Good.im _).mul (Good.const y))))).int

theorem term_avg (i k : Fin 4) (x y : ℝ) :
    (∫ z, term g j i k x y z ∂law AllMode) = gram i k * (x/2) := by
  have hl : Measurable[sees (pairSet j)] (fun z => kernel j z * (pulse j i z * pulse j k z)) :=
    (sees_kernel j).mul ((sees_pulse j i).mul (sees_pulse j k))
  have hr : Measurable[sees (pairSet j)ᶜ] (fun z => (shear g z).re *
      ((shear g z).re * x + (shear g z).im * y)) := by
    letI := sees (pairSet j)ᶜ
    have hr := Complex.measurable_re.comp (sees_shear g j)
    have hi := Complex.measurable_im.comp (sees_shear g j)
    exact hr.mul ((hr.mul_const x).add (hi.mul_const y))
  unfold term
  rw [split_integral hl hr,pulse_cov,shear_cov]

theorem contract (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (X P Q₀ Q₁ P₀ P₁ : E) :
    (∫ z, weight g j z * (T (wave j Q₀ Q₁ P₀ P₁ z) (wave j Q₀ Q₁ P₀ P₁ z)
        (hom g X P z) / 2) ∂law AllMode) = (T P₀ P₀ X + T P₁ P₁ X)/2 := by
  let v : Fin 4 → E := ![Q₀,Q₁,P₀,P₁]
  have hw (z : Labels) : wave j Q₀ Q₁ P₀ P₁ z = ∑ i : Fin 4, pulse j i z • v i := by
    rw [Fin.sum_univ_four]
    rfl
  let G := fun i k => term g j i k (T (v i) (v k) X) (T (v i) (v k) P)
  have he (z : Labels) : weight g j z * T (wave j Q₀ Q₁ P₀ P₁ z)
      (wave j Q₀ Q₁ P₀ P₁ z) (hom g X P z) = ∑ i, ∑ k, G i k z := by
    simp only [hw,map_sum,ContinuousLinearMap.sum_apply,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    simp only [hom,map_add,map_smul,smul_eq_mul,weight,G,term]
    ring
  simp_rw [← mul_div_assoc,he]
  have hi (i k) : Integrable (G i k) (law AllMode) := term_int g j i k _ _
  have hsum (i) := integral_finset_sum Finset.univ (fun k _ => hi i k)
  rw [integral_div,integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hi i k))]
  simp_rw [hsum]
  simp [G,term_avg,gram,Fin.sum_univ_four,v]
  ring

end Gaussian
namespace Panel
open LatticeCharge (Site)
variable {g : Fin 5} {j : Site} {F : ℝ → Labels → ℝ} {H : E → ℝ} {K : Set E}
  {d X P Q₀ Q₁ P₀ P₁ : E} (p : Panel g j F H K d X P Q₀ Q₁ P₀ P₁)
include p

theorem response : Tendsto (fun u => witness g j (F u) / u^3) (𝓝[>] 0)
    (𝓝 ((third H d P₀ P₀ X + third H d P₁ P₁ X)/2)) := by
  have h := p.integral_limit (Gaussian.centered j)
  rw [Gaussian.contract] at h
  exact h

end Panel

#print axioms Gaussian.contract
#print axioms Panel.response
end ADM.Quantum.AntiWick.Infinite.Signal
