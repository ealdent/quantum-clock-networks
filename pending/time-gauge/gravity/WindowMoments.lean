import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Determination by a tail of weighted moments

On a compact interval, polynomials in any real continuous injective
coordinate uniformly approximate every complex continuous function.
Discarding a finite prefix of moments multiplies the signal by a power
of that coordinate. Continuity removes the possible single zero.
-/
noncomputable section
namespace WindowMoments
open Set Filter MeasureTheory
open scoped Polynomial Interval ComplexConjugate Topology
set_option maxHeartbeats 600000

variable {s t : ℝ} {v : ℝ → ℝ} {F : ℝ → ℂ}

private theorem approximate (hv : ContinuousOn v (Icc s t)) (hi : InjOn v (Icc s t))
    (hf : ContinuousOn F (Icc s t)) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℂ[X], ∀ r ∈ Icc s t, ‖F r - p.eval (v r : ℂ)‖ ≤ ε := by
  let V : C(Icc s t, ℂ) := ⟨fun r => (v r : ℂ), Complex.continuous_ofReal.comp hv.restrict⟩
  let G : C(Icc s t, ℂ) := ⟨fun r => F r,hf.restrict⟩
  have realV : star V = V := by
    ext r
    simp [V]
  let A := StarAlgebra.adjoin ℂ {V}
  have sep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨V, ⟨V, ?_,rfl⟩, fun e => hxy (Subtype.ext (hi x.property y.property
      (Complex.ofReal_injective e)))⟩
    exact StarAlgebra.subset_adjoin ℂ _ (mem_singleton V)
  have dense : DenseRange (Polynomial.aeval (R := ℂ) V) := by
    have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
    have hr : range (Polynomial.aeval (R := ℂ) V) = (A : Set C(Icc s t, ℂ)) := by
      change _ = (A.toSubalgebra : Set C(Icc s t, ℂ))
      rw [show A.toSubalgebra = Algebra.adjoin ℂ {V} by
        simp [A, StarAlgebra.adjoin_toSubalgebra, Set.star_singleton,realV],
        Algebra.adjoin_singleton_eq_range_aeval]
      rfl
    rw [DenseRange,hr,dense_iff_closure_eq]
    change (A.topologicalClosure : Set C(Icc s t, ℂ)) = _
    rw [ht]
    rfl
  obtain ⟨p,hp⟩ := dense.exists_dist_lt G he
  refine ⟨p,fun r hr => ?_⟩
  let x : Icc s t := ⟨r,hr⟩
  have a := Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ x) V p
  rw [Polynomial.coe_aeval_eq_eval] at a
  change ‖G x - p.eval (V x)‖ ≤ ε
  have e : p.eval (V x) = Polynomial.aeval V p x := a
  rw [e,← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist x).trans hp.le

private theorem poly_zero (hst : s < t) (hv : ContinuousOn v (Icc s t))
    (hf : ContinuousOn F (Icc s t))
    (h : ∀ n : ℕ, (∫ r in s..t, F r * (v r : ℂ)^n) = 0) (p : ℂ[X]) :
    (∫ r in s..t, F r * p.eval (v r : ℂ)) = 0 := by
  have int (q : ℂ[X]) : IntervalIntegrable (fun r => F r * q.eval (v r : ℂ)) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst.le]
    exact hf.mul (q.continuous.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn hv))
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    simp only [Polynomial.eval_add,mul_add]
    rw [intervalIntegral.integral_add (int p) (int q),a,b,add_zero]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,← mul_assoc,mul_right_comm (F _) a]
    rw [intervalIntegral.integral_mul_const,h n,zero_mul]

private theorem all_zero (hst : s < t) (hv : ContinuousOn v (Icc s t))
    (hi : InjOn v (Icc s t)) (hf : ContinuousOn F (Icc s t))
    (h : ∀ n : ℕ, (∫ r in s..t, F r * (v r : ℂ)^n) = 0) :
    EqOn F 0 (Icc s t) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hc : ContinuousOn (fun r => conj (F r)) (Icc s t) :=
    Complex.continuous_conj.comp_continuousOn hf
  have estimate (ε : ℝ) (he : 0 < ε) :
      ‖∫ r in s..t, F r * conj (F r)‖ ≤ K * ε * |t-s| := by
    obtain ⟨p,hp⟩ := approximate hv hi hc he
    have a : IntervalIntegrable (fun r => F r * conj (F r)) volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hst.le]
      exact hf.mul hc
    have b : IntervalIntegrable (fun r => F r * p.eval (v r : ℂ)) volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hst.le]
      exact hf.mul (p.continuous.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn hv))
    rw [← sub_zero (∫ r in s..t, F r * conj (F r)),← poly_zero hst hv hf h p,
      ← intervalIntegral.integral_sub a b]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hst.le] at hr
    have mr := Ioc_subset_Icc_self hr
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hK r mr) (hp r mr) (norm_nonneg _) ((norm_nonneg _).trans (hK r mr))
  have ht : Tendsto (fun ε : ℝ => K * ε * |t-s|) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.const_mul K).mul_const |t-s|
  have z := ge_of_tendsto ht
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖∫ r in s..t, F r * conj (F r)‖ ≤ K * ε * |t-s|
      from mem_of_superset self_mem_nhdsWithin (fun x hx => estimate x hx))
  have eq := norm_eq_zero.mp (le_antisymm z (norm_nonneg _))
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,intervalIntegral.integral_ofReal,
    Complex.ofReal_eq_zero] at eq
  intro r hr
  change F r = 0
  by_contra hn
  have hp := intervalIntegral.integral_pos hst (hf.norm.pow 2)
    (fun _ _ => sq_nonneg _) ⟨r,hr,pow_pos (norm_pos_iff.mpr hn) _⟩
  exact hp.ne' eq


private theorem tail_zero (hst : s < t) (hv : ContinuousOn v (Icc s t))
    (hi : InjOn v (Icc s t)) (hf : ContinuousOn F (Icc s t))
    (h : ∀ᶠ n : ℕ in atTop, (∫ r in s..t, F r * (v r : ℂ)^n) = 0) :
    ∀ r ∈ Icc s t, v r ≠ 0 → F r = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let G := fun r => F r * (v r : ℂ)^N
  have hg : ContinuousOn G (Icc s t) :=
    hf.mul ((Complex.continuous_ofReal.comp_continuousOn hv).pow N)
  have mz (n : ℕ) : (∫ r in s..t, G r * (v r : ℂ)^n) = 0 := by
    simp only [G,mul_assoc,← pow_add]
    exact hN (N+n) (Nat.le_add_right _ _)
  intro r hr hn
  have e : F r * (v r : ℂ)^N = 0 := all_zero hst hv hi hg mz hr
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (mt Complex.ofReal_eq_zero.mp hn))

/-- Only local injectivity and continuity on the measurement window are needed.
An injective coordinate can pass through zero at one point. -/
theorem unique_of_injOn (hst : s < t) (hv : ContinuousOn v (Icc s t))
    (hi : InjOn v (Icc s t)) (hf : ContinuousOn F (Icc s t))
    (h : ∀ᶠ n : ℕ in atTop, (∫ r in s..t, F r * (v r : ℂ)^n) = 0) :
    EqOn F 0 (Icc s t) := by
  have off := tail_zero hst hv hi hf h
  intro r hr
  change F r = 0
  by_cases e : v r = 0
  · let Z := {x | x ∈ Icc s t ∧ F x = 0}
    have hc : IsClosed Z := isClosed_Icc.isClosed_eq hf continuousOn_const
    have sub (x : ℝ) (hx : x ∈ Icc s t) (he : x ≠ r) : x ∈ Z :=
      ⟨hx,off x hx fun h0 => he (hi hx hr (h0.trans e.symm))⟩
    suffices r ∈ Z from this.2
    rcases lt_or_eq_of_le hr.2 with hr' | rfl
    · have z : Ioc r t ⊆ Z := fun x hx => sub x ⟨hr.1.trans hx.1.le,hx.2⟩ hx.1.ne'
      have cl := closure_minimal z hc
      rw [closure_Ioc hr'.ne] at cl
      exact cl (left_mem_Icc.mpr hr'.le)
    · have z : Ico s r ⊆ Z := fun x hx => sub x ⟨hx.1,hx.2.le⟩ hx.2.ne
      have cl := closure_minimal z hc
      rw [closure_Ico hst.ne] at cl
      exact cl (right_mem_Icc.mpr hst.le)
  · exact off r hr e

/-- A tail of complex moments uniquely determines a continuous response
on a nontrivial compact interval in any strictly increasing nonzero clock. -/
theorem unique {s t : ℝ} (hst : s < t) {v : ℝ → ℝ} (hv : Continuous v)
    (hi : StrictMono v) (hn : ∀ r, v r ≠ 0) {F : ℝ → ℂ} (hf : Continuous F)
    (h : ∀ᶠ n : ℕ in Filter.atTop, (∫ r in s..t, F r * (v r : ℂ)^n) = 0) :
    Set.EqOn F 0 (Set.Icc s t) :=
  fun r hr => tail_zero hst hv.continuousOn hi.injective.injOn hf.continuousOn h r hr (hn r)

#print axioms unique
#print axioms unique_of_injOn
end WindowMoments
