import SplitKinetic

/-! # The separated normal action on the complex function domain

At fixed configuration and separation, the result is a complex-linear
functional on the wave domain. No domain preservation is presumed for
nonzero separations. The punctured limit equals the existing normal
operator evaluated at that configuration.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Filter
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J)
  (z : B.Config) (k : B.Kernel) (U : B.Form)
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

def splitH (F : Poly B.Form) (d : Point) :=
  -B.splitKinetic z k F d + avg (B.read z U) * B.calculus.val z F

theorem splitH_congr {F G : Poly B.Form} (h : ∀ q, B.calculus.val q F = B.calculus.val q G) :
    B.splitH z k U F = B.splitH z k U G := by
  funext d
  rw [splitH, splitH, B.split_congr z k h, h]

theorem splitH_add (F G : Poly B.Form) (d : Point) :
    B.splitH z k U (.add F G) d = B.splitH z k U F d + B.splitH z k U G d := by
  simp only [splitH, split_add, Calculus.val, Poly.ev_add]
  ring

theorem splitH_smul (a : ℝ) (F : Poly B.Form) (d : Point) :
    B.splitH z k U (.mul (.lit a) F) d = a * B.splitH z k U F d := by
  have hz : translate d 0 = 0 := eval_ext fun x => by rw [eval_translate, map_zero, map_zero]
  simp only [splitH, split_mul, split_lit, Calculus.val, Calculus.grad, Poly.ev_lit, Poly.ev_mul,
    splitPair, map_zero, Pi.zero_apply, hz, mul_zero, zero_mul, Finset.sum_const_zero]
  ring

theorem continuous_splitH (F : Poly B.Form) : Continuous (B.splitH z k U F) :=
  (B.continuous_split z k F).neg.add continuous_const

theorem splitH_zero (F : Poly B.Form) :
    B.splitH z k U F 0 =
      Poly.ev (B.calculus.value z) (Poly.H (B.normal k U).N U F) := by
  rw [splitH, Poly.ev_H, B.split_zero z k U]
  rfl

theorem splitH_limit (F : Poly B.Form) :
    Tendsto (B.splitH z k U F) (𝓝[≠] (0 : Point))
      (𝓝 (Poly.ev (B.calculus.value z) (Poly.H (B.normal k U).N U F))) := by
  rw [← splitH_zero]
  exact (B.continuous_splitH z k U F).continuousAt.continuousWithinAt

private def amplitude (d : Point) (F G : Poly B.Form) :=
  (B.splitH z k U F d : ℂ) + Complex.I * B.splitH z k U G d

private def evaluateSplit (d : Point) (ψ : Domain.Wave B.calculus.value) : ℂ :=
  B.amplitude z k U d ψ.property.choose ψ.property.choose_spec.choose

private theorem evaluate_wave (d : Point) (F G : Poly B.Form) :
    B.evaluateSplit z k U d (Domain.wave B.calculus.value F G) =
      B.amplitude z k U d F G := by
  let ψ := Domain.wave B.calculus.value F G
  have eq := Domain.amp_inj B.calculus.value
    (show Domain.amp B.calculus.value ψ.property.choose ψ.property.choose_spec.choose =
      Domain.amp B.calculus.value F G from ψ.property.choose_spec.choose_spec)
  unfold evaluateSplit amplitude
  rw [B.splitH_congr z k U eq.1, B.splitH_congr z k U eq.2]

def splitOperator (d : Point) : Domain.Wave B.calculus.value →ₗ[ℂ] ℂ where
  toFun := B.evaluateSplit z k U d
  map_add' ψ χ := by
    obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
    obtain ⟨P,Q,rfl⟩ := Domain.cases _ χ
    rw [show Domain.wave B.calculus.value F G + Domain.wave B.calculus.value P Q =
      Domain.wave _ (.add F P) (.add G Q) from Subtype.ext (Domain.amp_add _ F G P Q).symm]
    simp only [evaluate_wave, amplitude, splitH_add, Complex.ofReal_add]
    ring
  map_smul' a ψ := by
    obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
    rw [show a • Domain.wave B.calculus.value F G =
      Domain.wave _ (Domain.scale1 a F G) (Domain.scale2 a F G) from
        Subtype.ext (Domain.amp_scale _ a F G).symm]
    simp only [evaluate_wave, amplitude, Domain.scale1, Domain.scale2, splitH_add, splitH_smul,
      smul_eq_mul, RingHom.id_apply]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem splitOperator_wave (d : Point) (F G : Poly B.Form) :
    B.splitOperator z k U d (Domain.wave B.calculus.value F G) =
    (B.splitH z k U F d : ℂ) + Complex.I * B.splitH z k U G d :=
  B.evaluate_wave z k U d F G

theorem splitOperator_limit (ψ : Domain.Wave B.calculus.value) :
    Tendsto (fun d => B.splitOperator z k U d ψ) (𝓝[≠] (0 : Point))
      (𝓝 ((Calculus.H B.locality (B.normal k U) ψ).val z)) := by
  obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
  simp only [splitOperator_wave, Calculus.H_wave, normal_U]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (B.splitH_limit z k U F)).add
    (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (B.splitH_limit z k U G)))

theorem splitOperator_axis (ψ : Domain.Wave B.calculus.value) (i : Fin 3) :
    Tendsto (fun t : ℝ => B.splitOperator z k U (t • axis i) ψ) (𝓝[≠] 0)
      (𝓝 ((Calculus.H B.locality (B.normal k U) ψ).val z)) :=
  (B.splitOperator_limit z k U ψ).comp (punctured_axis i)

#print axioms splitH_congr
#print axioms splitH_limit
#print axioms splitOperator
#print axioms splitOperator_wave
#print axioms splitOperator_limit
#print axioms splitOperator_axis
end Wheeler.Region
