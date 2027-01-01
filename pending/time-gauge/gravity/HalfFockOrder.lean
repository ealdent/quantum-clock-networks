import HalfFock
import HalfDomain
import WeightOrderSquares

/-! # Pointwise order for a sign-restricted ADM image
The Gaussian is faithful for polynomials on all real half-densities.
The positive cone of the original metric variables can be strictly
larger than its cone of Hermitian squares.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Weight Weight.OrderTest
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

def orderWitness : P := field 1 * ((field 1 - 1) * (field 1 - 1))

theorem orderWitness_val (h : R) :
    orderWitness.val h = ((avg h * (avg h - 1)^2 : ℝ) : ℂ) := by
  change B 1 h * ((B 1 h - 1) * (B 1 h - 1)) = _
  simp only [B,one_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,pow_two]

theorem orderWitness_expect : expect orderWitness = -2 := by
  have b : B 1 1 = 1 := by rw [B,one_mul,avg_one,Complex.ofReal_one]
  have d1 : d 1 (field 1 - 1) = 1 := by
    rw [map_sub,d_field,b,lit_one,d_one,sub_zero]
  rw [orderWitness,stein,d_mul,d1,one_mul,mul_one,map_add,map_sub,expect_field,expect_one]
  norm_num

private theorem mean_nonneg (h : R) (hh : ∀ x, 0 ≤ eval x h) : 0 ≤ avg h := by
  by_cases hp : ∃ x, 0 < eval x h
  · obtain ⟨x,hx⟩ := hp
    exact (avg_pos_of_point _ hh x hx).le
  push_neg at hp
  have e : h = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (hp x) (hh x)
  rw [e,map_zero]

theorem orderWitness_nonneg (h : R) (hh : ∀ x, 0 ≤ eval x h) :
    Nonneg (orderWitness.val h) :=
  ⟨_,mul_nonneg (mean_nonneg h hh) (sq_nonneg _),orderWitness_val h⟩

def coordinate (v : Interaction) : Half.Space v := label (Half.generator_allowed v 1)

def orderInput (v : Interaction) : Half.Space v :=
  let y := coordinate v - unit (Half.Allowed v)
  times (coordinate v) (times y y)

theorem orderInput_val (v : Interaction) (z : Q) :
    (orderInput v).val.val z =
      orderWitness.val (region.read z halfDensity * region.read z v.val) := by
  let h := region.read z halfDensity * region.read z v.val
  have e : (coordinate v).val.val z = (avg h:ℂ) := by
    rw [coordinate,label_val]
    change (avg (region.read z (Half.generator v 1)) : ℂ) = _
    rw [Half.generator,smearedHalf_one,map_mul]
  rw [orderWitness_val]
  change (times (coordinate v) (times _ _)).val.val z = _
  rw [times_val,times_val]
  change (coordinate v).val.val z *
    (((coordinate v).val.val z - (unit (Half.Allowed v)).val.val z) *
      ((coordinate v).val.val z - (unit (Half.Allowed v)).val.val z)) = _
  rw [e,unit_val]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,pow_two]
  rfl

theorem orderInput_nonneg (v : Interaction) (hv : ∀ z x, 0 ≤ eval x (region.read z v.val)) :
    Pointwise (orderInput v) := by
  intro z
  rw [orderInput_val]
  apply orderWitness_nonneg
  intro x
  rw [map_mul,read_halfDensity]
  exact mul_nonneg (Real.sqrt_nonneg _) (hv z x)

theorem quartic_nonneg (m k Λ : ℝ) (hk : 0 ≤ k) (hΛ : 0 ≤ Λ) (z : Q) (x : Point) :
    0 ≤ eval x (region.read z (Half.effective (Interaction.quartic m k) Λ).val) := by
  change 0 ≤ eval x (region.read z ((Interaction.quartic m k).val + constR L (2*Λ)))
  rw [map_add,Interaction.quartic_val]
  simp only [map_add,map_mul,map_pow,constR,AlgHom.commutes]
  change 0 ≤ m^2/2 * eval x (phi z)^2 + k/24 * eval x (phi z)^4 + 2*Λ
  positivity

theorem orderInput_image (v : Interaction) (π : Half.Space v →ₗ[ℂ] P)
    (h1 : π (unit (Half.Allowed v)) = 1) (hg : π (coordinate v) = field 1)
    (hm : ∀ p q, π (times p q) = π p * π q) :
    π (orderInput v) = orderWitness := by
  have e : π (coordinate v - unit (Half.Allowed v)) =
      π (coordinate v) - π (unit (Half.Allowed v)) := by
    apply eq_sub_of_add_eq
    rw [← map_add]
    apply congrArg π
    apply OrderTest.ext
    intro z
    change (coordinate v).val.val z - (unit (Half.Allowed v)).val.val z +
      (unit (Half.Allowed v)).val.val z = (coordinate v).val.val z
    exact sub_add_cancel _ _
  simp only [orderInput,hm,e,hg,h1,orderWitness]

theorem no_metric_order (v : Interaction) (hv : ∀ z x, 0 ≤ eval x (region.read z v.val))
    (π : Half.Space v →ₗ[ℂ] P) (h1 : π (unit (Half.Allowed v)) = 1)
    (hg : π (coordinate v) = field 1) (hm : ∀ p q, π (times p q) = π p * π q) :
    ¬ OrderPositive (expect.comp π) := by
  intro h
  obtain ⟨r,hr,e⟩ := h _ (orderInput_nonneg v hv)
  rw [LinearMap.comp_apply, orderInput_image v π h1 hg hm, orderWitness_expect] at e
  have he := congrArg Complex.re e
  norm_num at he
  linarith

#print axioms orderWitness_expect
#print axioms orderWitness_nonneg
#print axioms orderInput_nonneg
#print axioms quartic_nonneg
#print axioms no_metric_order
end ADM.Quantum.HalfFock
