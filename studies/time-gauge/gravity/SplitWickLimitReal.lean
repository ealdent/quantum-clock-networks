import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Bounded-degree complex polynomials tested only at real configurations -/
noncomputable section
namespace ADM.SplitWick.Wave
open MvPolynomial Filter Topology
variable {σ : Type}

def realValue (x : σ → ℝ) (p : MvPolynomial σ ℂ) : ℂ :=
  eval (fun i => (x i:ℂ)) p

theorem real_ext {p q : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℝ, realValue x p = realValue x q) : p = q := by
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  intro y hy
  choose x hx using fun i => hy i (Set.mem_univ _)
  rw [←funext hx]
  exact h x

abbrev Space (σ : Type) (D : ℕ) := ↥(restrictTotalDegree σ ℂ D)

def observe (D : ℕ) (x : σ → ℝ) : Module.Dual ℂ (Space σ D) :=
  (aeval (R:=ℂ) (fun i => (x i:ℂ))).toLinearMap.comp (restrictTotalDegree σ ℂ D).subtype

theorem observe_apply (D : ℕ) (x : σ → ℝ) (p : Space σ D) :
    observe D x p = realValue x p.val := rfl

variable [Finite σ]

/-- The linear span of evaluations on real configurations is the complex dual. -/
theorem real_span (D : ℕ) :
    Submodule.span ℂ (Set.range (observe (σ:=σ) D)) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro p hp
  by_contra! h
  apply hp
  apply Subtype.ext
  apply real_ext
  intro x
  rw [Submodule.coe_zero]
  have hz := h (observe D x) ⟨x,rfl⟩
  exact hz.trans (map_zero _).symm

variable {D : ℕ} (p : ℕ → Space σ D) (f : (σ → ℝ) → ℂ)

/-- Each linear functional is a finite linear combination of real samples. -/
theorem dual_limit (h : ∀ x, Tendsto (fun j => observe D x (p j)) atTop (𝓝 (f x)))
    (φ : Module.Dual ℂ (Space σ D)) : ∃ z, Tendsto (fun j => φ (p j)) atTop (𝓝 z) := by
  have hm : φ ∈ Submodule.span ℂ (Set.range (observe (σ:=σ) D)) := by
    rw [real_span]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    exact ⟨_, h x⟩
  | zero => exact ⟨0,tendsto_const_nhds⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,hu.add hv⟩
  | smul c a _ ha =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨c*u,hu.const_mul c⟩

/-- A pointwise limit on real inputs is represented by one bounded-degree
polynomial. Every fixed complex linear functional converges to its value there. -/
theorem bounded_limit (h : ∀ x, Tendsto (fun j => observe D x (p j)) atTop (𝓝 (f x))) :
    ∃ q : Space σ D, (∀ x, realValue x q.val = f x) ∧
      ∀ φ : Module.Dual ℂ (Space σ D), Tendsto (fun j => φ (p j)) atTop (𝓝 (φ q)) := by
  choose z hz using dual_limit p f h
  let L : Module.Dual ℂ (Module.Dual ℂ (Space σ D)) := {
    toFun := z
    map_add' := fun a b => tendsto_nhds_unique (hz (a+b)) ((hz a).add (hz b))
    map_smul' := fun c a => tendsto_nhds_unique (hz (c • a)) ((hz a).const_mul c)
  }
  let q := (Module.evalEquiv ℂ (Space σ D)).symm L
  have he (φ : Module.Dual ℂ (Space σ D)) : φ q = z φ :=
    Module.apply_evalEquiv_symm_apply _ _ φ L
  refine ⟨q,fun x => ?_,fun φ => by rw [he]; exact hz φ⟩
  rw [←observe_apply,he]
  exact tendsto_nhds_unique (hz _) (h x)

#print axioms real_ext
#print axioms observe_apply
#print axioms real_span
#print axioms dual_limit
#print axioms bounded_limit
end ADM.SplitWick.Wave
