import GowdySingleAccuracy

/-! # One physical instrument with a finite alphabet

The index of the tested quadrature is part of the outcome. For each
shot within the instrument the index is chosen uniformly. This is a
finite list of bounded linear maps on the original system, with exactly
conserved total probability.
-/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

structure Instrument (A E : Type) [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  branch : A → (E →L[ℂ] E)
  unit : ∀ x, ∑ i, ‖branch i x‖^2 = ‖x‖^2

def Instrument.Symmetric (B : Instrument A E) :=
  ∀ i x y, ⟪B.branch i x,y⟫_ℂ = ⟪x,B.branch i y⟫_ℂ

/-- A real scalar model used solely for predicting and bounding the outcome law. -/
structure Model (A : Type) [Fintype A] where
  amp : A → ℝ
  unit : ∑ i, amp i ^ 2 = 1

def Model.chance (p : Model A) (i : A) := p.amp i ^ 2

theorem Model.sum_chance (p : Model A) : ∑ i, p.chance i = 1 := p.unit

def err (B : Instrument A E) (p : Model A) (x : E) :=
  ∑ i, ‖B.branch i x - p.amp i • x‖^2

def mix (J : Type) [Fintype J] : ℝ := (Real.sqrt (Fintype.card J))⁻¹

variable [Nonempty J]

theorem mix_pos (J : Type) [Fintype J] [Nonempty J] : 0 < mix J := by
  have hp := Fintype.card_pos (α:=J)
  unfold mix
  positivity

theorem mix_sq (J : Type) [Fintype J] [Nonempty J] :
    Fintype.card J * mix J ^ 2 = (1 : ℝ) := by
  have hp : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [mix,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']

def model (q : J → ℝ) : Model (J × Bool) where
  amp a := mix J * amplitude (q a.1) a.2
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [mul_pow,←Finset.mul_sum,amplitude_unit,mul_one,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mix_sq]

theorem model_cont {X : Type} [TopologicalSpace X] (q : X → J → ℝ)
    (h : ∀ j, Continuous (fun x => q x j)) (i : J × Bool) :
    Continuous (fun x => (model (q x)).chance i) :=
  (continuous_const.mul ((amplitude_cont i.2).comp (h i.1))).pow 2

theorem model_inj {q r : J → ℝ} (hq : ∀ i, 0 < q i ∧ q i ≤ 1/2)
    (hr : ∀ i, 0 < r i ∧ r i ≤ 1/2)
    (he : ∀ a, (model q).chance a = (model r).chance a) : q = r := by
  funext j
  have h := he (j,true)
  simp only [Model.chance,model,mul_pow] at h
  exact amplitude_inj (hq j).1 (hr j).1 (hq j).2 (hr j).2
    (mul_left_cancel₀ (sq_pos_of_pos (mix_pos J)).ne' h)

variable [CompleteSpace E]

def trial (d : J → Dial E) : Instrument (J × Bool) E where
  branch a := mix J • (d a.1).kraus a.2
  unit x := by
    rw [Fintype.sum_prod_type]
    simp only [ContinuousLinearMap.smul_apply,norm_smul,
      Real.norm_of_nonneg (mix_pos J).le,mul_pow,←Finset.mul_sum,Dial.kraus_unit,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
    rw [mul_comm (mix J ^ 2),mix_sq,one_mul]

theorem trial_symm (d : J → Dial E) : (trial d).Symmetric := by
  intro a x y
  simp only [trial,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Dial.kraus_symm]

theorem trial_err (d : J → Dial E) (q : J → ℝ) (x : E) :
    err (trial d) (model q) x ≤ (mix J)^2 * ∑ j, 4 * ‖(d j).B x - q j • x‖^2 := by
  rw [err,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  simp only [trial,model,ContinuousLinearMap.smul_apply,mul_smul,←smul_sub,norm_smul,
    Real.norm_of_nonneg (mix_pos J).le,mul_pow,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((d j).error x (q j)) (sq_nonneg _)

#print axioms trial
#print axioms trial_err
#print axioms model_inj

end ADM.Gowdy.Single
