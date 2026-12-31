import HorizontalGaugeAngular

/-! # The material velocity of a lapse and its leading coefficient

Pulling the inverse metric back to the material chart changes the
prescribed spatial shift into a quadratic form on the lapse gradient.
Both the sign of this rate and the acceleration rate matter in the shell test. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Material

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Cov (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

/-- The shift at a point, in terms of the differential J of the chart
and the material inverse metric b. -/
def shift (J : E →L[ℝ] E) (b : Cov E →L[ℝ] E) (l : Cov E) : E :=
  J (b (l.comp J))

def rate (b : Cov E →L[ℝ] E) (dY : Cov E) : ℝ := -(dY (b dY))

theorem principal {f : E → ℝ} {g : E → E} {y : E} {J : E →L[ℝ] E}
    {b : Cov E →L[ℝ] E} {l : Cov E} {γ : ℝ → E}
    (hg : HasFDerivAt g J y) (hf : HasFDerivAt f l (g y)) (hγ : γ 0 = g y)
    (h : HasDerivAt γ (-shift J b l) 0) :
    HasDerivAt (fun t => f (γ t)) (rate b (fderiv ℝ (f ∘ g) y)) 0 := by
  rw [(hf.comp y hg).fderiv]
  have hd : HasFDerivAt f l (γ 0) := by rw [hγ]; exact hf
  simpa only [map_neg,shift,rate,Function.comp_def,ContinuousLinearMap.comp_apply]
    using hd.comp_hasDerivAt 0 h

/-- Here D is the variation of the lapse. The material inverse
metric remains fixed under spatial transport. -/
theorem acceleration {b : Cov E →L[ℝ] E} (hb : ∀ x y : Cov E, x (b y) = y (b x))
    {dY : ℝ → Cov E} {dD : Cov E} (hd : HasDerivAt dY dD 0) :
    HasDerivAt (fun t => rate b (dY t)) (-2 * dY 0 (b dD)) 0 := by
  have ht := (hd.clm_apply (b.hasFDerivAt.comp_hasDerivAt 0 hd)).neg
  rw [Function.comp_apply,hb dD] at ht
  convert ht using 1
  ring

open Angular Matrix

/-- At fixed lapse gradient, the leading matrix-jet perturbation
A Z of the material frame gives perturbation -Z v of v=A⁻¹ dY. -/
theorem leading (A Z : Table) (v dv : V) (hi : Function.Injective A.mulVec)
    (he : A *ᵥ dv + (A*Z) *ᵥ v = 0) : dv = -(Z *ᵥ v) := by
  apply hi
  rw [mulVec_neg]
  rw [← mulVec_mulVec] at he
  exact eq_neg_of_add_eq_zero_left he

def coefficient (v : V) : Table := Matrix.of fun i j => 2 * v i * v j

theorem weight (Z : Table) (v : V) :
    -(2 * ∑ i, v i * (-(Z *ᵥ v) i)) =
      ∑ i, ∑ j, coefficient v i j * Z i j := by
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec,dotProduct,mul_neg,neg_neg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coefficient,Matrix.of_apply]
  ring

theorem mass (v : V) :
    (∑ i, ∑ j, (coefficient v i j)^2) = 4 * (Angular.sq v)^2 := by
  rw [Angular.sq,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coefficient,Matrix.of_apply]
  ring

theorem mass_pos {v : V} (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, (coefficient v i j)^2 := by
  rw [mass]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hp : 0 < Angular.sq v := (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
    (f:=fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  positivity

#print axioms principal
#print axioms acceleration
#print axioms leading
#print axioms weight
#print axioms mass_pos
end Material
end ADM.MovingGauge.Horizontal
