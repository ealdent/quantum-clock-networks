import HalfPhysicalDual
import HalfPhysicalDense
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Algebraic physical form versus the kinematical Hilbert space

The distribution solving all constraints is algebraically positive.
Its graph on embedded polynomials is dense in the full product,
and one nonzero field already excludes nonzero weak Hilbert solutions.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 870000

theorem no_weak_joint {v : Space} (h : ∀ f : R, ∀ p : P, ⟪v,embed (field f * p)⟫_ℂ = 0) :
    v = 0 := weak_zero (f := 1) one_ne_zero (h 1)

theorem dense_origin_kernel : Dense (embed '' (LinearMap.ker origin : Set P)) := by
  intro x
  refine closure_mono ?_ (dense_field (f := 1) one_ne_zero x)
  rintro _ ⟨p,rfl⟩
  exact ⟨_,origin_normal 1 p,rfl⟩

theorem origin_graph_dense : DenseRange (fun p => (embed p,origin p)) := by
  rintro ⟨x,z⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨p,hp,rfl⟩,he⟩ :=
    Metric.mem_closure_iff.mp (dense_origin_kernel (x - embed (lit z))) ε hε
  change origin p = 0 at hp
  refine ⟨_,⟨p+lit z,rfl⟩,?_⟩
  have hz : origin (lit z) = z := rfl
  dsimp only
  rw [Prod.dist_eq,map_add,map_add,hp,hz,zero_add,dist_self,max_lt_iff]
  refine ⟨?_,hε⟩
  rw [dist_eq_norm] at he ⊢
  rwa [add_comm (embed p),← sub_sub]

theorem origin_no_continuous (T : Space → ℂ) (ht : Continuous T) :
    ¬ ∀ p : P, T (embed p) = origin p := by
  intro h
  have e := continuous_zero (f := 1) one_ne_zero ht
    (fun p => (h _).trans (origin_normal 1 p)) (embed 1)
  rw [h,origin_one] at e
  exact one_ne_zero e

theorem no_bounded_extension : ¬ ∃ T : Space →L[ℂ] ℂ, ∀ p, T (embed p) = origin p := by
  rintro ⟨T,hT⟩
  exact origin_no_continuous T T.continuous hT

theorem origin_unbounded (c : ℝ) : ∃ p : P, origin p = 1 ∧ c * ‖embed p‖ < 1 := by
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := Metric.mem_closure_iff.mp (dense_origin_kernel (embed 1))
    (1 / (|c|+1)) (by positivity)
  change origin q = 0 at hq
  refine ⟨1-q,by rw [map_sub,origin_one,hq,sub_zero],?_⟩
  rw [map_sub]
  rw [dist_eq_norm,lt_div_iff₀ (by positivity),mul_comm] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) he

/-- The algebraic solution induces a one-dimensional physical quotient. -/
def phys (p : P) := conj (origin p) • origin

theorem phys_apply (p q : P) : phys p q = conj (origin p) * origin q := rfl

theorem phys_normal (p : P) (f : R) (q : P) : phys p (field f*q) = 0 := by
  rw [phys_apply,origin_normal,mul_zero]

theorem phys_D (p : P) (X : Vec R) (q : P) : phys p (D X q) = 0 := by
  rw [phys_apply,origin_D,mul_zero]

theorem phys_norm (p : P) : phys p p = ((‖origin p‖^2:ℝ):ℂ) :=
  (origin_mul (adj p) p).symm.trans (origin_square p)

theorem phys_onto : Function.Surjective origin := fun z => ⟨lit z,rfl⟩

theorem phys_unique (G : P → P →ₗ[ℂ] ℂ)
    (hs : ∀ p q, conj (G p q) = G q p) (hu : G 1 1 = 1)
    (hn : ∀ p, NormalSolution (G p)) (p : P) : G p = phys p := by
  rw [solution_eq (hn p),← hs 1 p,normalized_unique (hn 1) hu]
  rfl

/-- The span of all normal images already contains every spatial image. -/
def normalSpan : Submodule ℂ P :=
  Submodule.span ℂ {p | ∃ (f : R) (q : P), p = field f*q}

theorem residual_mem (p : P) : p - origin p • (1:P) ∈ normalSpan := by
  induction p using polys_induction with
  | constant z =>
    have e : origin (lit z) = z := rfl
    rw [e,← lit_mul,mul_one,sub_self]
    exact normalSpan.zero_mem
  | add p q ih ik =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact normalSpan.add_mem ih ik
  | step f p _ =>
    rw [origin_normal,zero_smul,sub_zero]
    exact Submodule.subset_span ⟨f,p,rfl⟩

theorem normalSpan_eq : normalSpan = LinearMap.ker origin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,p,rfl⟩
    exact origin_normal f p
  · intro p hp
    change origin p = 0 at hp
    simpa only [hp,zero_smul,sub_zero] using residual_mem p

theorem spatial_mem (X : Vec R) (p : P) : D X p ∈ normalSpan := by
  rw [normalSpan_eq]
  exact origin_D X p

def physicalLine : (P ⧸ LinearMap.ker origin) ≃ₗ[ℂ] ℂ :=
  LinearMap.quotKerEquivOfSurjective (M := P) (R := ℂ) (M₂ := ℂ) origin phys_onto

theorem physicalLine_mk (p : P) : physicalLine (Submodule.Quotient.mk p) = origin p := rfl

#print axioms normalSpan_eq
#print axioms spatial_mem
#print axioms physicalLine_mk
#print axioms no_weak_joint
#print axioms dense_origin_kernel
#print axioms origin_graph_dense
#print axioms origin_no_continuous
#print axioms no_bounded_extension
#print axioms origin_unbounded
#print axioms phys_normal
#print axioms phys_D
#print axioms phys_norm
#print axioms phys_onto
#print axioms phys_unique
end ADM.Quantum.HalfFock
