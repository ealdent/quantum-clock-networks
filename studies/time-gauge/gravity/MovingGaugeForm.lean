import MovingGaugeVolume

/-! # An obstruction already on two form tests

The coefficient is needed just on x. If it acts by multiplication, it
also acts on T x and gives T(weight). No derivative of a weighted vector
and no product of unbounded normal operators enters this formulation. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice Slice.GroupLaw Slice.Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Op E} {x : E}

structure FormTerm (T : Op E) (x : E) where
  flow : ℝ → Op E
  group : GroupLaw flow
  rate : ℝ
  char : Character flow T rate
  weight : E
  base : E
  dbase : HasDerivAt (fun t => flow t x) base 0

namespace FormTerm

theorem dtest (d : FormTerm T x) :
    HasDerivAt (fun t => d.flow t (T x)) (T d.base + d.rate • T (x - T x)) 0 :=
  d.char.deriv d.group d.dbase

/-- The skew spatial form on (T x, x). -/
def spatial (d : FormTerm T x) : ℂ :=
  (⟪T d.weight,d.base⟫_ℂ - ⟪deriv (fun t => d.flow t (T x)) 0,d.weight⟫_ℂ)/2

variable [CompleteSpace E]

theorem real_spatial (d : FormTerm T x) (ht : IsSelfAdjoint T) :
    2 * d.spatial.re = -d.rate * (⟪T (x-T x),d.weight⟫_ℂ).re := by
  have hs : ⟪T d.weight,d.base⟫_ℂ = ⟪d.weight,T d.base⟫_ℂ := ht.isSymmetric _ _
  have hr : (⟪d.weight,T d.base⟫_ℂ).re = (⟪T d.base,d.weight⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  rw [spatial,d.dtest.deriv,hs,inner_add_left,← Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal,Complex.div_ofNat_re,Complex.sub_re,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hr]
  ring

end FormTerm

def response {ι : Type} [Fintype ι] (d : ι → FormTerm T x) : E :=
  ∑ i, (d i).rate • (d i).weight

variable [CompleteSpace E]

theorem form_spatial {ι : Type} [Fintype ι] (d : ι → FormTerm T x) (ht : IsSelfAdjoint T) :
    2 * (∑ i, (d i).spatial).re = -(⟪T (x - T x),response d⟫_ℂ).re := by
  simp only [response,inner_sum,Complex.re_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(d i).real_spatial ht,← Complex.coe_smul,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The normal commutator as a form on (T x, x), for u, v the two
normal outputs on x. Graph preservation gives outputs T u, T v on T x. -/
def normalForm (T : Op E) (u v : E) : ℂ := ⟪T u,v⟫_ℂ - ⟪T v,u⟫_ℂ

theorem normalForm_real (ht : IsSelfAdjoint T) (u v : E) : (normalForm T u v).re = 0 := by
  have hs : ⟪T v,u⟫_ℂ = ⟪v,T u⟫_ℂ := ht.isSymmetric _ _
  rw [normalForm,hs,Complex.sub_re,← inner_conj_symm,Complex.conj_re,sub_self]

theorem form_gap {ι : Type} [Fintype ι] (d : ι → FormTerm T x) (ht : IsSelfAdjoint T)
    (u v : E) : (⟪T (x-T x),response d⟫_ℂ).re ≤
      2 * ‖normalForm T u v - ∑ i, (d i).spatial‖ := by
  have h := Complex.re_le_norm (normalForm T u v - ∑ i, (d i).spatial)
  rw [Complex.sub_re,normalForm_real ht] at h
  linarith only [h,form_spatial d ht]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Op (Lp ℂ 2 μ)} {x y : Lp ℂ 2 μ} {θ b : Ω → ℝ}

/-- A form limit would require the response to vanish in one fixed
matrix element. Its strictly positive pointwise limit precludes this. -/
theorem no_form_limit {I : ℕ → Type} [∀ n, Fintype (I n)]
    (d : ∀ n, I n → FormTerm T x) (hs : IsSelfAdjoint T)
    (ht : Reads T θ) (he : ∀ᵐ z ∂μ, 0 < θ z ∧ θ z < 1)
    (hx : x ≠ 0) (hy : ⇑y =ᵐ[μ] fun z => (b z:ℂ) * x z) (hb : ∀ᵐ z ∂μ, 0 < b z)
    (hdiv : Tendsto (fun n => (⟪T (x-T x),response (d n)⟫_ℂ).re) atTop
      (𝓝 (⟪T (x-T x),y⟫_ℂ).re)) (u v : Lp ℂ 2 μ) :
    ¬ Tendsto (fun n => ∑ i, (d n i).spatial) atTop (𝓝 (normalForm T u v)) := by
  intro h
  have hw := hdiv.neg
  have h' := (Complex.continuous_re.continuousAt.tendsto.comp h).const_mul 2
  have hlim := tendsto_nhds_unique (h'.congr (fun n => form_spatial (d n) hs)) hw
  rw [normalForm_real hs] at hlim
  linarith only [hlim,volume_positive ht he hx hy hb]

#print axioms FormTerm.dtest
#print axioms form_spatial
#print axioms normalForm_real
#print axioms form_gap
#print axioms no_form_limit
end ADM.MovingGauge
