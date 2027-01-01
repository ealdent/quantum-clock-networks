import AlgebraicWeakHilbert
import GraphCriterion

/-! # Four explicit real diagonal tests for a spatially invariant input

The reference vector can be the unit. The auxiliary tests are polynomial
and need not themselves be spatially invariant. No spectral data enter. -/
noncomputable section
namespace ADM.Quantum.Algebraic.Weak
open TorusSpace Wheeler HJ HJ.Oscillation
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

def positive (f : R) := 1 + 1 + f
def plus (p : Wave) (f : R) := p + mult (test f) p
def minus (p : Wave) (f : R) := p - mult (test f) p

theorem positive_pair : Forward 1 ∧ Forward (positive (sn 0)) ∧ Forward (positive (cs 0)) := by
  refine ⟨fun x => by rw [map_one]; exact one_pos,?_,?_⟩ <;>
    intro x <;> have h := congrArg (eval x) (circle 0) <;>
    simp only [positive,map_add,map_pow,map_one] at h ⊢ <;>
    nlinarith [sq_nonneg (eval x (sn 0)),sq_nonneg (eval x (cs 0))]

theorem shift_positive (f : R) : S 1 (positive f) = S 1 f := by
  have h (r : R) := HH (Interaction.const 0) 0 1 r
  have e : Complex.I • S 1 (positive f) = Complex.I • S 1 f := by
    rw [← h,← h,positive,H_add,H_add,mul_add,mul_add,add_mul,add_mul]
    abel
  exact (smul_right_injective _ Complex.I_ne_zero) e

variable {σ : ℂ →+* ℂ} (F : Form σ) (p : Wave)
def contrast (f : R) := target F 1 (positive f) (plus p f) (plus p f) -
  target F 1 (positive f) (minus p f) (minus p f)

theorem contrast_eq (hp : p ∈ spatialKernel) (f : R) :
    contrast F p f = 2 * Complex.I * F p (S 1 f (mult (test f) p)) := by
  simp only [contrast,target,shift_positive,plus,minus,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,spatial_structure hp,zero_add,zero_sub,map_neg]
  ring

theorem four_identity (hp : p ∈ spatialKernel) :
    contrast F p (sn 0) + contrast F p (cs 0) = -4 * F p p := by
  have h : Free 1 p := ⟨spatial_structure hp _ _,spatial_structure hp _ _⟩
  have e := pair_action 1 p h
  simp only [one_mul,one_pow,avg_one,Complex.ofReal_one,mul_one] at e
  rw [contrast_eq F p hp,contrast_eq F p hp,← mul_add,← map_add,e,map_smul,smul_eq_mul]
  linear_combination 4 * F p p * Complex.I_sq

#print axioms positive_pair
#print axioms shift_positive
#print axioms contrast_eq
#print axioms four_identity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
def fourError (j : Wave →ₗ[ℂ] E) (C : R → Wave → ℂ) (f : R) (q : Wave) :=
  ‖C f q - target (pullback j) 1 (positive f) q q‖

theorem real_bound (j : Wave →ₗ[ℂ] E) (C : R → Wave → ℂ)
    (hc : ∀ f q, (C f q).re = 0) (f : R) :
    -(contrast (pullback j) p f).re ≤
      fourError j C f (plus p f) + fourError j C f (minus p f) := by
  let d := fun q => target (pullback j) 1 (positive f) q q
  have a := Complex.re_le_norm (C f (plus p f) - d (plus p f))
  have b := Complex.re_le_norm (d (minus p f) - C f (minus p f))
  rw [Complex.sub_re,hc] at a
  rw [Complex.sub_re,hc,norm_sub_rev] at b
  unfold contrast fourError
  rw [Complex.sub_re,neg_sub,sub_eq_add_neg,add_comm]
  rw [zero_sub] at a
  rw [sub_zero] at b
  exact add_le_add a b

theorem four_floor (hp : p ∈ spatialKernel) (j : Wave →ₗ[ℂ] E)
    (C : R → Wave → ℂ) (hc : ∀ f q, (C f q).re = 0) :
    4 * ‖j p‖^2 ≤
      (fourError j C (sn 0) (plus p (sn 0)) + fourError j C (sn 0) (minus p (sn 0))) +
      (fourError j C (cs 0) (plus p (cs 0)) + fourError j C (cs 0) (minus p (cs 0))) := by
  have e := add_le_add (real_bound p j C hc (sn 0)) (real_bound p j C hc (cs 0))
  rw [← neg_add,← Complex.add_re,four_identity _ p hp,pullback_diag] at e
  have y : (-4:ℂ) * (‖j p‖:ℂ)^2 = ((-4 * ‖j p‖^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [y,Complex.ofReal_re,neg_mul,neg_neg] at e
  exact e

theorem finite_floor (hp : p ∈ spatialKernel) (j : Wave →ₗ[ℂ] E)
    (C : R → Wave → ℂ) (hc : ∀ f q, (C f q).re = 0) :
    ∃ f q, (f = sn 0 ∨ f = cs 0) ∧ (q = plus p f ∨ q = minus p f) ∧
      ‖j p‖^2 ≤ fourError j C f q := by
  by_contra! h
  have a := h (sn 0) (plus p (sn 0)) (Or.inl rfl) (Or.inl rfl)
  have b := h (sn 0) (minus p (sn 0)) (Or.inl rfl) (Or.inr rfl)
  have c := h (cs 0) (plus p (cs 0)) (Or.inr rfl) (Or.inl rfl)
  have d := h (cs 0) (minus p (cs 0)) (Or.inr rfl) (Or.inr rfl)
  have t := add_lt_add (add_lt_add a b) (add_lt_add c d)
  have u := lt_of_le_of_lt (four_floor p hp j C hc) t
  have r (x : ℝ) : 4*x = x+x+(x+x) := by ring
  exact (lt_irrefl _) (u.trans_eq (r _).symm)

theorem unit_floor (j : Wave →ₗ[ℂ] E) (B : R → Wave → E)
    (hj : ‖j seed‖ = 1) :
    ∃ f q, (f = sn 0 ∨ f = cs 0) ∧ (q = plus seed f ∨ q = minus seed f) ∧
      1 ≤ ‖cross B 1 (positive f) q q - Complex.I * ⟪j q,j (S 1 (positive f) q)⟫_ℂ‖ := by
  have e := finite_floor seed (mem_spatialKernel.mpr D_seed) j
    (fun f q => cross B 1 (positive f) q q) (fun _ _ => cross_re _ _ _ _)
  rw [hj,one_pow] at e
  exact e

#print axioms four_floor
#print axioms finite_floor
#print axioms unit_floor
end ADM.Quantum.Algebraic.Weak
