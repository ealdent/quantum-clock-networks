import LocalHessianModes
import Mathlib.Algebra.Polynomial.Roots

/-! # The sum over the two real Fourier phases is even in frequency

Taking both phases eliminates the spatially oscillating terms before
integration. This works even for variable coefficients in a finite-order
linear differential operator. The integrated action will supply equality
of the two phase responses by translation symmetry. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

private theorem symbol (p : Lattice) (r : ℝ) (w : List I) :
    ∃ P Q : Polynomial ℝ, ∀ k : ℕ,
      word w (S p r k) = P.eval ((k:ℝ)^2) • S p r k +
        ((k:ℝ) * Q.eval ((k:ℝ)^2)) • C p r k ∧
      word w (C p r k) = P.eval ((k:ℝ)^2) • C p r k -
        ((k:ℝ) * Q.eval ((k:ℝ)^2)) • S p r k := by
  induction w with
  | nil =>
    refine ⟨1,0,fun k => ?_⟩
    simp [word,Contact.partials]
  | cons i w h =>
    obtain ⟨P,Q,h⟩ := h
    refine ⟨-(Polynomial.X * Polynomial.C (p i:ℝ) * Q),Polynomial.C (p i:ℝ) * P,fun k => ?_⟩
    have e (f : R) : word (i::w) f = chart.d i (word w f) := rfl
    rw [e,e,(h k).1,(h k).2]
    simp only [map_add,map_sub,Derivation.map_smul,dS,dC,Polynomial.eval_neg,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    constructor <;> apply eval_ext <;> intro x <;>
      simp only [map_add,map_sub,map_smul,smul_eq_mul] <;> ring

private theorem trace_row {f : Fields J → R} (hf : Differential f) (A : J → ℝ)
    (p : Lattice) (r : ℝ) (j : J) :
    ∃ P : Polynomial ℝ, ∀ k : ℕ,
      avg (f (profile A (S p r k)) * profile A (S p r k) j) +
      avg (f (profile A (C p r k)) * profile A (C p r k) j) =
        P.eval ((k:ℝ)^2) := by
  induction hf with
  | term a w i =>
    obtain ⟨P,Q,h⟩ := symbol p r w
    refine ⟨Polynomial.C (A i * A j * avg a) * P,fun k => ?_⟩
    have he :
        a * word w (profile A (S p r k) i) * profile A (S p r k) j +
        a * word w (profile A (C p r k) i) * profile A (C p r k) j =
          (A i * A j * P.eval ((k:ℝ)^2)) • a := by
      simp only [profile,word_smul,(h k).1,(h k).2]
      apply eval_ext
      intro x
      simp only [map_add,map_sub,map_mul,map_smul,smul_eq_mul,S_eval,C_eval]
      linear_combination (A i*A j*P.eval ((k:ℝ)^2)*eval x a) *
        Real.sin_sq_add_cos_sq ((k:ℝ)*phase p x+r)
    rw [← map_add,he,map_smul,smul_eq_mul,Polynomial.eval_mul,Polynomial.eval_C]
    ring
  | add _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    refine ⟨P+Q,fun k => ?_⟩
    rw [Polynomial.eval_add,← hP,← hQ,add_mul,add_mul,map_add,map_add]
    ring

def response (B : Module.End ℝ (Fields J)) (v : Fields J) := pairing (B v) v

theorem trace_polynomial {B : Module.End ℝ (Fields J)}
    (hB : ∀ j, Differential (fun v => B v j)) (A : J → ℝ) (p : Lattice) (r : ℝ) :
    ∃ P : Polynomial ℝ, ∀ k : ℕ,
      response B (profile A (S p r k)) + response B (profile A (C p r k)) = P.eval ((k:ℝ)^2) := by
  choose P h using fun j => trace_row (hB j) A p r j
  refine ⟨∑ j, P j,fun k => ?_⟩
  rw [response,response,pairing_def,pairing_def,← Finset.sum_add_distrib,
    Polynomial.eval_finset_sum]
  exact Finset.sum_congr rfl fun j _ => h j k

/-- A polynomial even in k cannot reproduce a nonzero multiple of k³
on the positive integral frequencies. -/
theorem cubic_zero (P : Polynomial ℝ) (c : ℝ)
    (h : ∀ k : ℕ, 0 < k → P.eval ((k:ℝ)^2) = (k:ℝ)^3 * c) : c = 0 := by
  have he : P.comp (Polynomial.X ^ 2) = Polynomial.X ^ 3 * Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun k : ℕ => ((k+1:ℕ):ℝ)) := by
      intro x y e
      exact Nat.succ.inj (Nat.cast_injective (R := ℝ) e)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨k,rfl⟩
    simp only [Set.mem_setOf_eq,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    exact h (k+1) (Nat.succ_pos _)
  have h₁ := congrArg (fun q : Polynomial ℝ => q.eval 1) he
  have h₂ := congrArg (fun q : Polynomial ℝ => q.eval (-1)) he
  norm_num [Polynomial.eval_comp] at h₁ h₂
  linarith

#print axioms trace_polynomial
#print axioms cubic_zero
end ADM.Quantum.LocalHessian
