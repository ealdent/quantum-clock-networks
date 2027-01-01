import DustEvolution
import DustDense
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A single orbit is cyclic for time translations

A closed invariant subspace containing the constant wave contains
its derivatives of every order and therefore every energy polynomial.
This also gives a criterion for weak decay of the full time evolution.
-/
noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace Polynomial

variable (B : Band)

/-- The image of the original cyclic vector. -/
def seed : B.Space := B.realize 1

theorem seed_ne : B.seed ≠ 0 :=
  fun h => one_ne_zero (B.realize_injective (h.trans (map_zero _).symm))

theorem seed_ae : ⇑B.seed =ᵐ[B.μ] fun _ => (1 : ℂ) := by
  simpa only [seed, Polynomial.eval_one] using B.realize_ae 1

theorem evolve_turn (t : ℝ) (f g : B.Space) :
    ⟪B.evolve t f, g⟫_ℂ = ⟪f, B.evolve (-t) g⟫_ℂ := by
  rw [← B.evolve_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem cyclic (K : Submodule ℂ B.Space) (closed : IsClosed (K : Set B.Space))
    (initial : B.seed ∈ K) (stable : ∀ t f, f ∈ K → B.evolve t f ∈ K) : K = ⊤ := by
  have energy_mem (f : B.Space) (hf : f ∈ K) : B.energy f ∈ K := by
    have d := B.schrodinger 0 f
    rw [B.evolve_zero, ContinuousLinearMap.one_apply] at d
    have h : (-Complex.I) • B.energy f ∈ K := by
      refine closed.mem_of_tendsto d.tendsto_slope_zero (Eventually.of_forall fun t => ?_)
      rw [zero_add, B.evolve_zero, ContinuousLinearMap.one_apply]
      exact (K.restrictScalars ℝ).smul_mem _ (K.sub_mem (stable t f hf) hf)
    have k := K.smul_mem Complex.I h
    rwa [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at k
  have all (n : ℕ) : B.realize (Polynomial.X ^ n) ∈ K := by
    induction n with
    | zero => rw [pow_zero]; exact initial
    | succ n ih => rw [pow_succ', ← B.energy_realize]; exact energy_mem _ ih
  have included : range B.realize ⊆ (K : Set B.Space) := by
    rintro _ ⟨p,rfl⟩
    change B.realize p ∈ K
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact K.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]
      exact K.smul_mem _ (all n)
  exact top_unique fun x _ => closure_minimal included closed (B.realize_dense x)

/-- Vectors whose matrix element against the orbit of f tends to zero
    at both ends of the time axis. -/
def fading (f : B.Space) : Submodule ℂ B.Space where
  carrier := {g | Tendsto (fun t => ⟪g, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y h k
    simpa only [Set.mem_setOf_eq, inner_add_left, add_zero] using Tendsto.add h k
  smul_mem' z _ h := by
    simpa only [Set.mem_setOf_eq, inner_smul_left, mul_zero] using h.const_mul ((starRingEnd ℂ) z)

theorem fading_closed (f : B.Space) : IsClosed (B.fading f : Set B.Space) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  change Tendsto (fun t => ⟪x, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp hx (ε / (2 * (‖f‖ + 1))) (by positivity)
  change Tendsto (fun t => ⟪z, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0) at hz
  filter_upwards [Metric.tendsto_nhds.mp hz (ε/2) (half_pos hε)] with t h
  rw [dist_zero_right] at h ⊢
  have e : ⟪x, B.evolve t f⟫_ℂ = ⟪x-z, B.evolve t f⟫_ℂ + ⟪z, B.evolve t f⟫_ℂ := by
    rw [inner_sub_left, sub_add_cancel]
  have b : ‖⟪x-z, B.evolve t f⟫_ℂ‖ ≤ ε/2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [B.evolve_norm, ← dist_eq_norm]
    calc
      _ ≤ ε / (2 * (‖f‖ + 1)) * (‖f‖ + 1) :=
        mul_le_mul d.le (by linarith) (norm_nonneg _) (by positivity)
      _ = ε/2 := by field_simp
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem fading_swap {f g : B.Space} (h : g ∈ B.fading f) : f ∈ B.fading g := by
  change Tendsto (fun t => ⟪g, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0) at h
  have k := (h.comp (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact).star
  rw [star_zero] at k
  refine k.congr fun t => ?_
  change (starRingEnd ℂ) ⟪g, B.evolve (-t) f⟫_ℂ = _
  rw [inner_conj_symm, B.evolve_turn, neg_neg]

theorem fading_full (f : B.Space) (h : B.seed ∈ B.fading f) : B.fading f = ⊤ := by
  apply B.cyclic _ (B.fading_closed f) h
  intro s g hg
  change Tendsto (fun t => ⟪g, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0) at hg
  refine (hg.comp (Homeomorph.addLeft (-s)).isClosedEmbedding.tendsto_cocompact).congr fun t => ?_
  change ⟪g, B.evolve (-s+t) f⟫_ℂ = ⟪B.evolve s g, B.evolve t f⟫_ℂ
  rw [B.evolve_turn, B.evolve_add, ContinuousLinearMap.mul_apply]

theorem fade_of_seed (h : B.seed ∈ B.fading B.seed) (g f : B.Space) :
    Tendsto (fun t => ⟪g, B.evolve t f⟫_ℂ) (cocompact ℝ) (𝓝 0) := by
  have hf : B.seed ∈ B.fading f := B.fading_swap (by rw [B.fading_full _ h]; trivial)
  change g ∈ B.fading f
  rw [B.fading_full f hf]
  trivial

#print axioms seed_ne
#print axioms seed_ae
#print axioms evolve_turn
#print axioms cyclic
#print axioms fading_closed
#print axioms fading_swap
#print axioms fading_full
#print axioms fade_of_seed
end DustEnergy.Band
