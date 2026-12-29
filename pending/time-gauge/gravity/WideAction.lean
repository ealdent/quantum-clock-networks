import OuterField

/-! # The domain of a second, independently split action

The first split takes actual waves into functions represented by polynomials
of enlarged labels. On this larger domain the outer action is well defined
on functions and agrees with the original split on local polynomials.
At a collision of contact graphs the formulas specify the regular
continuation only. The physical point-split statements exclude collisions.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Poly
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J) (k l : B.Kernel)
  (z : B.Config) (U V : B.Form)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

def outerH (F : Poly (Wide B.Form)) (p : Point × Point) :=
  -B.outerKin k l z F p + avg (B.read z U) * (B.wide k p.1).val z F

theorem outerH_cont (h : JointAction (l.A z)) (F : Poly (Wide B.Form)) :
    Continuous (B.outerH k l z U F) :=
  (B.outerKin_cont k l z h F).neg.add
    (continuous_const.mul ((B.wideValue_cont k z F).comp continuous_fst))

theorem outerH_congr {F G : Poly (Wide B.Form)} (p : Point × Point)
    (he : ∀ q, (B.wide k p.1).val q F = (B.wide k p.1).val q G) :
    B.outerH k l z U F p = B.outerH k l z U G p := by
  rw [outerH, outerH, B.outerKin_congr k l z p he, he]

theorem outerH_zero (F : Poly (Wide B.Form)) (d : Point) :
    B.outerH k l z U F (0,d) =
      B.splitH z l U (relabel (compress (B.normal k V).N) F) d := by
  rw [outerH, splitH, B.outerKin_zero k l z V, B.wide_eval_zero k V]

theorem outerH_inl (F : Poly B.Form) (p : Point × Point) :
    B.outerH k l z U (relabel Sum.inl F) p = B.splitH z l U F p.2 := by
  rw [outerH, splitH, outerKin_inl, wide_eval_inl]

theorem outerH_add (F G : Poly (Wide B.Form)) (p : Point × Point) :
    B.outerH k l z U (.add F G) p = B.outerH k l z U F p + B.outerH k l z U G p := by
  simp only [outerH, outerKin, outerField, map_add, Finset.sum_add_distrib,
    Calculus.val, Poly.ev_add]
  ring

theorem outerH_smul (a : ℝ) (F : Poly (Wide B.Form)) (p : Point × Point) :
    B.outerH k l z U (.mul (.lit a) F) p = a * B.outerH k l z U F p := by
  have hz : translate p.2 0 = 0 := eval_ext fun x => by rw [eval_translate, map_zero, map_zero]
  simp only [outerH, outerKin, outerField, Calculus.val, Calculus.grad,
    Poly.ev_lit, Poly.ev_mul, Pi.zero_apply, map_zero, hz, mul_zero, zero_mul, smul_zero,
    zero_add, add_zero, map_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Every finite inner split has its values in the bilocal function space. -/
def firstSplit (e : Point) : Domain.Wave B.calculus.value →ₗ[ℂ] Domain.Wave (B.wide k e).value where
  toFun ψ := ⟨fun q => B.splitOperator q k V e ψ, by
    obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
    refine ⟨liftH V F, liftH V G,?_⟩
    funext q
    rw [splitOperator_wave, Domain.amp]
    change (((B.wide k e).val q (liftH V F) : ℝ) : ℂ) +
      Complex.I * ((B.wide k e).val q (liftH V G) : ℝ) = _
    rw [wide_action, wide_action]⟩
  map_add' a b := Subtype.ext (funext fun q => map_add (B.splitOperator q k V e) a b)
  map_smul' c a := Subtype.ext (funext fun q => map_smul (B.splitOperator q k V e) c a)

theorem firstSplit_wave (e : Point) (F G : Poly B.Form) :
    B.firstSplit k V e (Domain.wave B.calculus.value F G) =
      Domain.wave (B.wide k e).value (liftH V F) (liftH V G) := by
  apply Subtype.ext
  funext q
  change B.splitOperator q k V e (Domain.wave B.calculus.value F G) =
    (((B.wide k e).val q (liftH V F) : ℝ) : ℂ) +
      Complex.I * ((B.wide k e).val q (liftH V G) : ℝ)
  rw [splitOperator_wave, wide_action, wide_action]

private def outerAmplitude (e d : Point) (F G : Poly (Wide B.Form)) :=
  (B.outerH k l z U F (e,d) : ℂ) + Complex.I * B.outerH k l z U G (e,d)

private def outerValue (e d : Point) (ψ : Domain.Wave (B.wide k e).value) : ℂ :=
  B.outerAmplitude k l z U e d ψ.property.choose ψ.property.choose_spec.choose

private theorem outerValue_wave (e d : Point) (F G : Poly (Wide B.Form)) :
    B.outerValue k l z U e d (Domain.wave (B.wide k e).value F G) =
      B.outerAmplitude k l z U e d F G := by
  let ψ := Domain.wave (B.wide k e).value F G
  have eq := Domain.amp_inj (B.wide k e).value
    (show Domain.amp (B.wide k e).value ψ.property.choose ψ.property.choose_spec.choose =
      Domain.amp (B.wide k e).value F G from ψ.property.choose_spec.choose_spec)
  unfold outerValue outerAmplitude
  rw [B.outerH_congr k l z U (e,d) eq.1, B.outerH_congr k l z U (e,d) eq.2]

def secondSplit (e d : Point) : Domain.Wave (B.wide k e).value →ₗ[ℂ] ℂ where
  toFun := B.outerValue k l z U e d
  map_add' ψ χ := by
    obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
    obtain ⟨P,Q,rfl⟩ := Domain.cases _ χ
    rw [show Domain.wave (B.wide k e).value F G + Domain.wave (B.wide k e).value P Q =
      Domain.wave _ (.add F P) (.add G Q) from Subtype.ext (Domain.amp_add _ F G P Q).symm]
    simp only [outerValue_wave, outerAmplitude, outerH_add, Complex.ofReal_add]
    ring
  map_smul' a ψ := by
    obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
    rw [show a • Domain.wave (B.wide k e).value F G =
      Domain.wave _ (Domain.scale1 a F G) (Domain.scale2 a F G) from
        Subtype.ext (Domain.amp_scale _ a F G).symm]
    simp only [outerValue_wave, outerAmplitude, Domain.scale1, Domain.scale2, outerH_add, outerH_smul,
      smul_eq_mul, RingHom.id_apply]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem secondSplit_wave (e d : Point) (F G : Poly (Wide B.Form)) :
    B.secondSplit k l z U e d (Domain.wave (B.wide k e).value F G) =
    (B.outerH k l z U F (e,d) : ℂ) + Complex.I * B.outerH k l z U G (e,d) :=
  B.outerValue_wave k l z U e d F G

theorem secondSplit_extends (e d : Point) (F G : Poly B.Form) :
    B.secondSplit k l z U e d
        (Domain.wave (B.wide k e).value (relabel Sum.inl F) (relabel Sum.inl G)) =
      B.splitOperator z l U d (Domain.wave B.calculus.value F G) := by
  rw [secondSplit_wave, splitOperator_wave, outerH_inl, outerH_inl]

#print axioms outerH_cont
#print axioms outerH_congr
#print axioms outerH_zero
#print axioms firstSplit
#print axioms firstSplit_wave
#print axioms secondSplit
#print axioms secondSplit_wave
#print axioms secondSplit_extends
end Wheeler.Region
