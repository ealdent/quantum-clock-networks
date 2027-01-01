import Ownstate
import Mathlib.Analysis.InnerProductSpace.Spectrum

/- **One state is divided until the matter has a state of its own in each part.** The matter `Q` has finitely many levels and is a part of something larger. What the matter shows in a state `x` of the larger thing is given by a positive operator on `Q`, the reduced state. Take a basis of `Q` in which this operator is diagonal, and let `p i` be the question whether the matter is in the state `q i` of this basis. The parts `p i x` add up to `x`, the matter is in the state `q i` in the part `p i x`, and for every quantity of the matter the parts together show what `x` shows (`divides`). This file has no time in it. -/
namespace Ownsplit
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Onlyeven (Inside view view_at)

section steps
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem step_add (u v v' : Q) : step u (v + v') = step u v + step u v' := ContinuousLinearMap.ext fun x => by
  rw [ContinuousLinearMap.add_apply, step_at, step_at, step_at, smul_add]

theorem step_smul (c : ℂ) (u v : Q) : step u (c • v) = c • step u v := ContinuousLinearMap.ext fun x => by
  rw [ContinuousLinearMap.smul_apply, step_at, step_at, smul_comm]

/-- The reverse of a step is the step back. -/
theorem step_star [CompleteSpace Q] (u v : Q) : adjoint (step u v) = step v u := ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, step_at, step_at, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- A quantity between two questions about states of the matter is a number times a step. -/
theorem cross (u v : Q) (X : Q →L[ℂ] Q) : step u u * X * step v v = ⟪u, X v⟫_ℂ • step v u := ContinuousLinearMap.ext fun x => by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, step_at, step_at, step_at, map_smul, inner_smul_right, smul_smul, mul_comm]

/-- The question whether the matter is in a state of length one, asked twice, is the question asked once. -/
theorem step_twice {q : Q} (h : ‖q‖ = 1) : step q q * step q q = step q q := ContinuousLinearMap.ext fun x => by
  rw [ContinuousLinearMap.mul_apply, step_at, step_at, inner_smul_right, inner_self_eq_norm_sq_to_K, h]
  simp

/-- The questions for all states of a basis leave nothing out. -/
theorem steps_one {ι : Type*} [Fintype ι] (q : OrthonormalBasis ι ℂ Q) : ∑ i, step (q i) (q i) = 1 := ContinuousLinearMap.ext fun v => by
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply]
  simp only [step_at]
  exact q.sum_repr' v

end steps

section inside
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}

/-- A part of something larger keeps finite sums. -/
theorem sum_inside (hE : Inside E) {ι : Type*} (s : Finset ι) (A : ι → Q →L[ℂ] Q) : E (∑ i ∈ s, A i) = ∑ i ∈ s, E (A i) :=
  map_sum (⟨⟨E, hE.add⟩, fun c A => hE.smul c A⟩ : (Q →L[ℂ] Q) →ₗ[ℂ] (W →L[ℂ] W)) A s

variable {ι : Type*} [Fintype ι]

/-- **A division of a state by states of the matter.** The states `q i` of the matter have the length one, the questions for them leave nothing out, and for every quantity `X` of the matter the parts of `x` together show what `x` shows. -/
structure Divides (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (x : W) (q : ι → Q) : Prop where
  unit : ∀ i, ‖q i‖ = 1
  all : ∑ i, step (q i) (q i) = 1
  apart : ∀ X : Q →L[ℂ] Q, ∑ i, ⟪E (step (q i) (q i)) x, E X (E (step (q i) (q i)) x)⟫_ℂ = ⟪x, E X x⟫_ℂ

theorem ask_star (hE : Inside E) (q : Q) : adjoint (E (step q q)) = E (step q q) := by rw [← hE.star, step_star]

theorem ask_twice (hE : Inside E) {q : Q} (h : ‖q‖ = 1) (y : W) : E (step q q) (E (step q q) y) = E (step q q) y := by
  rw [← ContinuousLinearMap.mul_apply, ← hE.mul, step_twice h]

/-- **The parts share out every state**, not only the one that was divided: their squared lengths add up to the squared length of the state. -/
theorem parts (hE : Inside E) {q : ι → Q} (unit : ∀ i, ‖q i‖ = 1) (all : ∑ i, step (q i) (q i) = 1) (y : W) : ∑ i, ‖E (step (q i) (q i)) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have e : ∀ i, ((‖E (step (q i) (q i)) y‖ ^ 2 : ℝ) : ℂ) = ⟪y, E (step (q i) (q i)) y⟫_ℂ := fun i => by
    rw [← Strength.sq_inner, ← adjoint_inner_right, ask_star hE, ask_twice hE (unit i)]
  have s : ((∑ i, ‖E (step (q i) (q i)) y‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun i _ => e i, ← inner_sum, ← ContinuousLinearMap.sum_apply, ← sum_inside hE, all, hE.one, ContinuousLinearMap.one_apply, Strength.sq_inner]
  exact_mod_cast s

end inside

section reduced
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}

/-- **The reduced state.** It is the operator on the matter that says what the matter shows in the state `x` of the larger thing. -/
noncomputable def reduced (hE : Inside E) (x : W) : Q →ₗ[ℂ] Q where
  toFun v := ∑ k, view hE x (step (stdOrthonormalBasis ℂ Q k) v) • stdOrthonormalBasis ℂ Q k
  map_add' v v' := by simp only [step_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [step_smul, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem reduced_inner (hE : Inside E) (x : W) (u v : Q) : ⟪u, reduced hE x v⟫_ℂ = ⟪x, E (step u v) x⟫_ℂ := by
  have e : step u v = ∑ k, ⟪u, stdOrthonormalBasis ℂ Q k⟫_ℂ • step (stdOrthonormalBasis ℂ Q k) v := by
    conv_lhs => rw [Evenmix.all_steps (step u v)]
    exact Finset.sum_congr rfl fun k _ => by rw [step_at, step_smul]
  rw [← view_at hE, e, map_sum]
  show ⟪u, ∑ k, view hE x (step (stdOrthonormalBasis ℂ Q k) v) • stdOrthonormalBasis ℂ Q k⟫_ℂ = _
  rw [inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, map_smul, smul_eq_mul, mul_comm]

theorem reduced_sym (hE : Inside E) (x : W) : (reduced hE x).IsSymmetric := fun v u => by
  rw [← inner_conj_symm, reduced_inner, reduced_inner, inner_conj_symm, ← adjoint_inner_right, ← hE.star, step_star]

/-- **Every state can be divided.** The states `q i` are a basis of the matter in which the reduced state is diagonal. -/
theorem divides (hE : Inside E) (x : W) : ∃ q : Fin (Module.finrank ℂ Q) → Q, Divides E x q := by
  set b := (reduced_sym hE x).eigenvectorBasis rfl with hb
  have off : ∀ i j, i ≠ j → ⟪x, E (step (b i) (b j)) x⟫_ℂ = 0 := fun i j ij => by
    rw [← reduced_inner hE, hb, (reduced_sym hE x).apply_eigenvectorBasis rfl, inner_smul_right, b.orthonormal.2 ij, mul_zero]
  have all := steps_one b
  refine ⟨fun i => b i, fun i => b.orthonormal.1 i, all, fun X => ?_⟩
  have e : X = ∑ i, ∑ j, step (b i) (b i) * X * step (b j) (b j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, all, mul_one, one_mul]
  have l : ∀ i, ⟪E (step (b i) (b i)) x, E X (E (step (b i) (b i)) x)⟫_ℂ = ⟪b i, X (b i)⟫_ℂ * ⟪x, E (step (b i) (b i)) x⟫_ℂ := fun i => by
    rw [← adjoint_inner_right, ask_star hE, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← hE.mul, ← hE.mul, cross, hE.smul, ContinuousLinearMap.smul_apply, inner_smul_right]
  have r : ⟪x, E X x⟫_ℂ = ∑ i, ⟪b i, X (b i)⟫_ℂ * ⟪x, E (step (b i) (b i)) x⟫_ℂ := by
    conv_lhs => rw [e]
    rw [sum_inside hE, ContinuousLinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inside hE, ContinuousLinearMap.sum_apply, inner_sum, Finset.sum_eq_single i]
    · rw [cross, hE.smul, ContinuousLinearMap.smul_apply, inner_smul_right]
    · intro j _ ji
      rw [cross, hE.smul, ContinuousLinearMap.smul_apply, inner_smul_right, off j i ji, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [r]
  exact Finset.sum_congr rfl fun i _ => l i

end reduced

#print axioms step_add
#print axioms step_smul
#print axioms step_star
#print axioms cross
#print axioms step_twice
#print axioms steps_one
#print axioms sum_inside
#print axioms ask_star
#print axioms ask_twice
#print axioms parts
#print axioms reduced_inner
#print axioms reduced_sym
#print axioms divides
end Ownsplit
