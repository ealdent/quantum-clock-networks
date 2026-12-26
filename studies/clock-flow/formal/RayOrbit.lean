import ClockFlow.RayFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Cardinality

/-! A continuum of distinct conjugates, and a stability bound
independent of the length of a finite menu. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Static Real Topology Filter Finset
variable {I A B S D : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (T : Basis I A B)

theorem orbit_injective (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B) (i : I) :
    Function.Injective (fun x => turn T.panel (ray i (arctan x))) := by
  intro x y eq
  have p := (Basis.positive a b T.dim).1
  have u : 0 < coeff T i := lt_of_lt_of_le (by positivity) (coeff_floor T a b i)
  have e := separation T a b i (arctan x) (arctan y)
  change turn T.panel (ray i (arctan x)) = turn T.panel (ray i (arctan y)) at eq
  rw [eq] at e
  have h : phase (arctan x) = phase (arctan y) := by
    by_contra w
    have v := mul_pos u (pow_pos (norm_sub_pos_iff.mpr w) 2)
    exact (not_le_of_gt v) (by simpa [gapSq] using e)
  have z := congrArg Complex.im h
  simp only [phase,Complex.exp_ofReal_mul_I_im] at z
  exact arctan_injective (strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self (arctan_mem_Ioo x))
    (Set.Ioo_subset_Icc_self (arctan_mem_Ioo y)) z)

theorem continuum (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (R : S → Panel I) (i : I) (X : D → I → I → ℂ)
    (common : ∀ d, reduceAt (X d) i)
    (natural : ∀ θ, (∀ d, turnOp (X d) θ = X d) → ∃ s, turn T.panel θ = R s) :
    Uncountable (Set.range R) := by
  have mem (x : ℝ) : turn T.panel (ray i (arctan x)) ∈ Set.range R := by
    obtain ⟨s,e⟩ := natural _ (fun d => fixed (common d) (arctan x))
    exact ⟨s,e.symm⟩
  let f (x : ℝ) : Set.range R := ⟨_,mem x⟩
  apply Function.Injective.uncountable (f := f)
  intro x y e
  exact orbit_injective T a b i (congrArg Subtype.val e)

variable [Finite S] [Fintype D]

theorem local_cost (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (R : S → Panel I) (i : I) (L : ℝ) (X : D → I → I → ℂ)
    (cover : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s,
      gapSq (turn T.panel (ray i t)) (R s) ≤ L^2*∑ d, phaseChange (X d) (ray i t)) :
    coeff T i ≤ L^2*∑ d, touch (X d) i := by
  apply local_lower T a b R i
  filter_upwards [cover] with t h
  simpa only [cost_ray,← sum_mul,← mul_assoc] using h

theorem all_cost (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (R : S → Panel I) (L : ℝ) (X : D → I → I → ℂ)
    (cover : ∀ i : I, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s,
      gapSq (turn T.panel (ray i t)) (R s) ≤ L^2*∑ d, phaseChange (X d) (ray i t)) :
    1 ≤ 4*L^2*∑ d, off (X d) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    (coeff_floor T a b i).trans (local_cost T a b R i L X (cover i))
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    sum_comm (f := fun i d => touch (X d) i)] at h
  simp only [total_touch,← mul_sum] at h
  have p := (Basis.positive a b T.dim).1
  rw [show (Fintype.card I:ℝ)*(1/(2*Fintype.card I))=1/2 by field_simp] at h
  linarith only [h]

omit [Fintype D] in
theorem one_state_cost (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (R : S → Panel I) (L : ℝ) (ρ : I → I → ℂ)
    (cover : ∀ i : I, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s,
      gapSq (turn T.panel (ray i t)) (R s) ≤ L^2 * phaseChange ρ (ray i t)) :
    1 ≤ 4*L^2*off ρ := by
  have w := all_cost T a b R L (fun _ : Unit => ρ) (by simpa using cover)
  simpa using w

end ClockFlow.PhaseOrbit
