import Frozen
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- All constraints are kept, and the interactions may change from reading to
   reading. If they may do so freely, the constraints say nothing. If only
   numbers vary, nothing is gained. -/
namespace Vary
open Finset Table Bend Curve Frozen

variable {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Fintype ι] [DecidableEq ι]
  {η : ι → K} {p : ι → Derivation K B B} {l : ι → ι → Derivation K B B} {r : ι → ι → ι → ι → B}

/-! ## Free variation -/

section free
open Matrix
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A shift of the readings acts on each entry of a table of functions. -/
def each (D : Derivation K B B) (M : Matrix N N B) : Matrix N N B := M.map D

omit [DecidableEq N] in
theorem each_mul (D : Derivation K B B) (M M' : Matrix N N B) : each D (M * M') = each D M * M' + M * each D M' := by
  ext a b
  simp only [each, map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by ring

/-- **If the interactions may vary freely, every history is a solution.** Give
    the other systems any state at each reading, ψ = U v, where U is
    invertible and v is fixed. There are operators M D for every shift D of
    the clocks such that D ψ + M D ψ = 0. The curvature does not matter, and
    the constraints agree with each other for every pair of shifts. -/
theorem anything (U V : Matrix N N B) (inv : V * U = 1) (v : N → B) (fixed : ∀ (D : Derivation K B B) a, D (v a) = 0) :
    ∃ M : Derivation K B B → Matrix N N B, (∀ D a, D ((U *ᵥ v) a) + (M D *ᵥ (U *ᵥ v)) a = 0) ∧
      ∀ D E, each D (M E) - each E (M D) + (M D * M E - M E * M D) = M (com D E) := by
  have inv' : U * V = 1 := mul_eq_one_comm.mp inv
  refine ⟨fun D => -(each D U * V), fun D a => ?_, fun D E => ?_⟩
  · have h1 : D ((U *ᵥ v) a) = (each D U *ᵥ v) a := by
      simp only [mulVec, dotProduct, each, map_apply, map_sum, Derivation.leibniz, fixed, smul_eq_mul]
      exact sum_congr rfl fun c _ => by ring
    rw [h1, mulVec_mulVec, Matrix.neg_mul, Matrix.mul_assoc, inv, Matrix.mul_one, neg_mulVec, Pi.neg_apply, add_neg_cancel]
  · have one : ∀ D : Derivation K B B, each D (1 : Matrix N N B) = 0 := fun D => by
      ext a b; simp only [each, map_apply, one_apply, Matrix.zero_apply]; split_ifs <;> simp
    have dV : ∀ D : Derivation K B B, each D V = -(V * each D U * V) := fun D => by
      have h := one D
      rw [← inv, each_mul] at h
      have h' := congrArg (· * V) h
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, inv', Matrix.mul_one] at h'
      rw [Matrix.mul_assoc]; exact eq_neg_of_add_eq_zero_left h'
    have two : each D (each E U) - each E (each D U) = each (com D E) U := by
      ext a b; simp only [each, map_apply, Matrix.sub_apply, com_apply]
    have neg : ∀ (D : Derivation K B B) (M : Matrix N N B), each D (-M) = -each D M := fun D M => by
      ext a b; simp only [each, map_apply, Matrix.neg_apply, map_neg]
    show each D (-(each E U * V)) - each E (-(each D U * V)) + (-(each D U * V) * -(each E U * V) -
      -(each E U * V) * -(each D U * V)) = -(each (com D E) U * V)
    rw [neg, neg, each_mul, each_mul, dV, dV, ← two]
    simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    abel

end free

/-! ## Only numbers vary -/

variable {V : Type*} [AddCommGroup V] [Module K V] {Λ : K} {P : ι → V →ₗ[K] V} {L : ι → ι → V →ₗ[K] V} {ψ : V →ₗ[K] B}

/-- The operators are the same at each reading, up to numbers A i that may
    depend on it, as for a charge in an electric and magnetic field. -/
structure Charged (Λ : K) (p : ι → Derivation K B B) (l : ι → ι → Derivation K B B) (P : ι → V →ₗ[K] V)
    (L : ι → ι → V →ₗ[K] V) (A : ι → B) (ψ : V →ₗ[K] B) : Prop where
  steps : ∀ i v, p i (ψ v) = ψ (P i v) + A i * ψ v
  spins : ∀ i j v, l i j (ψ v) = ψ (L i j v)
  table : ∀ i j v, P i (P j v) - P j (P i v) = Λ • L i j v

variable {A : ι → B}

/-- The curvature equals the symmetric pattern and the strength of the field. -/
theorem force (C : Curved η p l r) (T : Charged Λ p l P L A ψ) (i j : ι) (v : V) :
    algebraMap K B 2⁻¹ * ∑ k, ∑ m, sg B η k * sg B η m * r i j k m * ψ (L k m v) - algebraMap K B Λ * ψ (L i j v) =
      (p i (A j) - p j (A i)) * ψ v := by
  have h : com (p i) (p j) (ψ v) = algebraMap K B Λ * ψ (L i j v) + (p i (A j) - p j (A i)) * ψ v := by
    rw [← Algebra.smul_def, ← map_smul, ← T.table, map_sub, com_apply]
    simp only [T.steps, map_add, Derivation.leibniz, smul_eq_mul]
    ring
  have h' := h
  rw [C.bend, mix_apply] at h'
  simp only [T.spins] at h'
  rw [h']; ring

/-- The curvature minus Λ can be undone at every reading, by the numbers s. -/
def Undone (Λ : K) (η : ι → K) (r : ι → ι → ι → ι → B) (s : ι → ι → ι → ι → B) : Prop :=
  ∀ x : ι → ι → B, (∀ k m, x k m = - x m k) → ∀ k m, x k m = ∑ i, ∑ j, s k m i j *
    (algebraMap K B 2⁻¹ * ∑ a, ∑ c, sg B η a * sg B η c * r i j a c * x a c - algebraMap K B Λ * x i j)

/-- **Numbers do not help.** If only numbers vary, every amplitude of the
    other system changes by the same factor. The ratio of two amplitudes is
    the same at each reading, and no idle constraint changes anything. -/
theorem numbers [CharZero K] (C : Curved η p l r) (T : Charged Λ p l P L A ψ) {s : ι → ι → ι → ι → B} (G : Undone Λ η r s)
    (three : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j) (v w : V) :
    (∀ i j, l i j (ψ v) = 0) ∧ (∀ i j, (p i (A j) - p j (A i)) * ψ v = 0) ∧ ∀ i, p i (ψ v) * ψ w = ψ v * p i (ψ w) := by
  have anti : ∀ v k m, ψ (L k m v) = - ψ (L m k v) := fun v k m => by
    rw [← T.spins, ← T.spins, C.clocks.anti k m, Derivation.neg_apply]
  let c : ι → ι → B := fun k m => ∑ i, ∑ j, s k m i j * (p i (A j) - p j (A i))
  have factor : ∀ k m v, ψ (L k m v) = c k m * ψ v := fun k m v => by
    have h := G (fun k m => ψ (L k m v)) (anti v) k m
    simp only [force C T] at h
    rw [h]; simp only [c, sum_mul, mul_assoc]
  have unit : ∀ j x, (algebraMap K B (η j) * algebraMap K B (η j)) * x = x := fun j x => by
    have := C.clocks.sg_sq j; unfold sg at this; rw [this, one_mul]
  have none : ∀ i m v, ψ (L i m v) = 0 := fun i m v => by
    by_cases im : i = m
    · subst im
      have := anti v i i
      exact twice K (by linear_combination this)
    obtain ⟨j, ji, jm⟩ := three i m
    have h := DFunLike.congr_fun (C.clocks.table i j j m) (ψ v)
    rw [com_apply, T.spins, T.spins, T.spins, T.spins, factor, factor, factor, factor] at h
    simp only [Derivation.smul_apply, d_self, d_ne (Ne.symm ji), d_ne jm,
      d_ne im, zero_smul, sub_zero, add_zero, Algebra.smul_def, T.spins, factor] at h
    rw [factor, ← unit j (c i m * ψ v)]
    linear_combination -(algebraMap K B (η j)) * h
  refine ⟨fun i j => by rw [T.spins, none], fun i j => ?_, fun i => ?_⟩
  · rw [← force C T]; simp [none]
  · obtain ⟨j, ji, _⟩ := three i i
    have h : ∀ v, p i (ψ v) = algebraMap K B (η j) * l i j (A j) * ψ v := fun v => by
      have h := DFunLike.congr_fun (C.clocks.turn i j j) (ψ v)
      rw [com_apply, T.steps, T.spins, none, map_zero, sub_zero, map_add, T.spins, none, Derivation.leibniz, T.spins, none,
        d_self, d_ne (Ne.symm ji), zero_smul, sub_zero, Derivation.smul_apply, Algebra.smul_def (η j), zero_add,
        smul_zero, zero_add, smul_eq_mul] at h
      rw [← unit j (p i (ψ v))]
      linear_combination -(algebraMap K B (η j)) * h
    rw [h v, h w]; ring

#print axioms anything
#print axioms force
#print axioms numbers
end Vary
