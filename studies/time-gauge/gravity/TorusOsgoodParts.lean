import TorusOsgoodWick

/-! # Integration by parts in each actual finite-volume Gaussian coordinate -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (joint joint_pos law_finite law_integral)
variable [Fintype κ] [DecidableEq κ] {f : CF κ}

def score (i : κ) (a : ℂ) : CF κ := fun z => conj a * z i + a * conj (z i)

omit [Fintype κ] [DecidableEq κ] in
theorem score_pol (i : κ) (a : ℂ) : WPoly (score i a) :=
  ((WPoly.scalar _).mul (WPoly.direct i)).add ((WPoly.scalar _).mul (WPoly.inverse i))

theorem joint_line (i : κ) (a : ℂ) : Line (axis i a) (fun z => (joint z:ℂ))
    (fun z => -((joint z:ℂ) * score i a z)) := by
  intro z
  let u := axis i a
  let r : ℂ := ∏ j ∈ Finset.univ.erase i, (density (z j):ℂ)
  have hj (t : ℝ) : (joint (z+t • u):ℂ) =
      Complex.exp (-((z+t • u) i * conj ((z+t • u) i))) / (π:ℂ) * r := by
    rw [joint,Complex.ofReal_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_neg,
        ← Complex.ofReal_exp,density,Complex.ofReal_div]
    unfold r
    apply Finset.prod_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [u,axis,h]
  change HasDerivAt (fun t : ℝ => (joint (z+t • u):ℂ)) _ 0
  rw [funext hj]
  have e := (((((line_coord u i).mul (line_coord u i).star) z).neg.cexp).div_const (π:ℂ)).mul_const r
  apply e.congr_deriv
  have q := hj 0
  simp only [Pi.neg_apply,zero_smul,add_zero] at q ⊢
  rw [q]
  simp only [score,u,axis,Pi.single_eq_same]
  ring

omit [DecidableEq κ] in
theorem integral_density (hf : Integrable f (law κ)) :
    Integrable (fun z => (joint z:ℂ) * f z) volume := by
  have hm : Measurable (fun z : κ → ℂ => ENNReal.ofReal (joint z)) := by
    apply Measurable.ennreal_ofReal
    unfold joint density
    fun_prop
  rw [law_finite,integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [ENNReal.toReal_ofReal (joint_pos _).le,Complex.real_smul] using hf

theorem gaussian_line (i : κ) (a : ℂ) (h : Lines f) (hf : Integrable f (law κ))
    (hd : Integrable (along (axis i a) f) (law κ))
    (hs : Integrable (fun z => score i a z * f z) (law κ)) :
    (∫ z, along (axis i a) f z ∂law κ) = ∫ z, score i a z * f z ∂law κ := by
  have ni : Integrable (fun z => -((joint z:ℂ) * score i a z) * f z) volume := by
    simpa only [neg_mul,mul_assoc] using (integral_density hs).neg
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℂ) (μ:=volume) (v:=axis i a)
    (f:=fun z => (joint z:ℂ)) (f':=fun z => -((joint z:ℂ) * score i a z))
    (g:=f) (g':=along (axis i a) f) ni (integral_density hd) (integral_density hf)
    (joint_line i a) (h _)
  rw [law_integral,law_integral]
  change (∫ z, (joint z:ℂ) * along (axis i a) f z) =
    - ∫ z, -((joint z:ℂ) * score i a z) * f z at e
  simpa only [neg_mul,mul_assoc,integral_neg,neg_neg] using e

#print axioms gaussian_line
end ADM.Quantum.Osgood
