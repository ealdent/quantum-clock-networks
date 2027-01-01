import Everyage

/- **Every state of a universe with any amount of matter in it is a mixture of universes, each with its own amount and its own time.**

In `Everysize` the energy of the content has to be known up to less than the Planck energy. For all the matter of a universe this is not so. But the amount of matter at rest and the amount of light never change in this setting. `Q i` picks the states with the amount `i` (`Sorted`), and the state can be spread over the amounts as widely as one likes (`Open`).

**What is proved.** The part of the state with the amount `i` is itself a state without time of a universe that has exactly this amount (`own_universe`). A question that does not ask for the amount finds no superposition of amounts (`no_superposition`). Both are exact. So for every state, every such question and a smooth window for the size, the answer is a sum over the amounts and over the two directions. In each part the content follows Schrödinger's equation in a universe that expands or contracts as Friedmann's equation says for this amount (`any_amount`). The error is of the order `1 / K`.

At the same size a body is older in a universe that contains less (`older`). So there is not one time for the whole state. There is one for each amount of matter.

What this does not show. There are finitely many amounts. The amounts of matter and light must not change, so nothing may turn into light. The energies `H` and `L` of what is watched still have to be known to better than the Planck energy. -/
namespace Amounts
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Everyuniverse Everyage Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {I : Type*} [Fintype I] [DecidableEq I]

/-- **The amount of matter as a quantity of the content.** `Q i` picks the states in which the universe contains the amount `i` of matter and light. The amounts exclude each other, together they are everything, and they never change. -/
structure Sorted [CompleteSpace W] (Q : I → W →L[ℂ] W) : Prop where
  once : ∀ i j x, Q i (Q j x) = if i = j then Q i x else 0
  all : ∀ x, ∑ i, Q i x = x
  self : ∀ i, adjoint (Q i) = Q i

/-- **The equation without time of a universe that can contain any amount of matter.** The state can be any superposition of the amounts `i`, each with its own light `r i` and matter `m i` in Friedmann's equation. The spread of the amounts has no limit. On top of this there are bodies with the inner energy `H` and light with the energy `L`. -/
structure Open (K : ℝ) (r m : I → ℝ) (k e : ℝ) (Q : I → W →L[ℂ] W) (H L : W →L[ℂ] W) (α β : ℝ) (Ψ G : ℝ → W) : Prop where
  slope : ∀ a ∈ Icc α β, HasDerivAt Ψ (G a) a
  law : ∀ a ∈ Icc α β, HasDerivAt G (-((K ^ 2 : ℝ) • ∑ i, friedmann (r i) (m i) k e a • Q i (Ψ a) + (2 * K : ℝ) • filled H L a (Ψ a))) a

variable [CompleteSpace W] {K k e α β : ℝ} {r m : I → ℝ} {Q : I → W →L[ℂ] W} {H L : W →L[ℂ] W} {Ψ G : ℝ → W}

/-- **Each amount of matter has its own universe.** The part of the state with the amount `i` obeys the equation without time of a universe that contains exactly this amount. This holds exactly. -/
theorem own_universe (s : Sorted Q) (qH : ∀ i x, Q i (H x) = H (Q i x)) (qL : ∀ i x, Q i (L x) = L (Q i x)) (o : Open K r m k e Q H L α β Ψ G) (i : I) (pos : ∀ a ∈ Icc α β, 0 < friedmann (r i) (m i) k e a) :
    Timeless K (speed (r i) (m i) k e) (filled H L) α β (fun a => Q i (Ψ a)) (fun a => Q i (G a)) where
  slope a ha := Smoothstory.through ((Q i).restrictScalars ℝ) (o.slope a ha)
  law a ha := (Smoothstory.through ((Q i).restrictScalars ℝ) (o.law a ha)).congr_deriv (by
    have sm : ∀ (c : ℝ) (x : W), Q i (c • x) = c • Q i x := fun c x => by rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    show Q i _ = _
    rw [map_neg, map_add, sm, sm, map_sum]
    have one : ∑ j, Q i (friedmann (r j) (m j) k e a • Q j (Ψ a)) = friedmann (r i) (m i) k e a • Q i (Ψ a) := by
      simp only [sm, s.once, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have two : Q i (filled H L a (Ψ a)) = filled H L a (Q i (Ψ a)) := by
      rw [filled, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, sm, qH, qL]
      rfl
    rw [one, two, smul_smul, speed, Real.sq_sqrt (pos a ha).le])

/-- **A question that does not ask for the amount of matter finds no superposition of amounts.** Its answer is the sum of the answers for each amount. This holds exactly. -/
theorem no_superposition (s : Sorted Q) (B : W →L[ℂ] W) (qB : ∀ i x, Q i (B x) = B (Q i x)) (x : W) : ‖B x‖ ^ 2 = ∑ i, ‖B (Q i x)‖ ^ 2 := by
  have sum : ∀ y : W, ‖y‖ ^ 2 = ∑ i, ‖Q i y‖ ^ 2 := fun y => by
    have a : ∀ i, ((‖Q i y‖ ^ 2 : ℝ) : ℂ) = ⟪y, Q i y⟫_ℂ := fun i => by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Q i y)
      push_cast
      rw [show ((‖Q i y‖ : ℝ) : ℂ) ^ 2 = ⟪Q i y, Q i y⟫_ℂ from this.symm, ← adjoint_inner_right, s.self, s.once, if_pos rfl]
    have b : ((‖y‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖Q i y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [a]
      rw [← inner_sum, s.all]
      push_cast
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y).symm
    exact_mod_cast b
  rw [sum (B x)]
  simp only [qB]

/-- **Every state of a universe with any amount of matter is, for questions about the bodies and the light in it, a mixture of universes.** `Ψ` is any solution of the equation without time, in which the amount of matter may be spread as widely as one likes. Ask a question `B` that does not ask for the amount, and see the size through a smooth window `f`. The answer is a sum over the amounts `i` and over the two directions. In the part `v i` the universe contains the amount `i` and expands, in the part `w i` it contracts, and in each of them the content follows Schrödinger's equation with the expansion that Friedmann's equation gives for this amount. The error is of the order `1 / K`. -/
theorem any_amount (ab : α < β) (α0 : 0 ≤ α) (pos : ∀ i, ∀ a ∈ Icc α β, 0 < friedmann (r i) (m i) k e a) (s : Sorted Q) (sH : adjoint H = H) (sL : adjoint L = L) (qH : ∀ i x, Q i (H x) = H (Q i x)) (qL : ∀ i x, Q i (L x) = L (Q i x))
    {f f₁ : ℝ → ℝ} (df : ∀ a ∈ Icc α β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc α β)) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Open K r m k e Q H L α β Ψ G →
      ∃ v w : I → ℝ → W, (∀ i, v i α = growing K (speed (r i) (m i) k e) (phase (r i) (m i) k e α) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α) ∧ (∀ i, w i α = shrinking K (speed (r i) (m i) k e) (phase (r i) (m i) k e α) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α) ∧
        (∀ i, ∀ a ∈ Icc α β, HasDerivAt (v i) (-(Complex.I • pull (speed (r i) (m i) k e) (filled H L) a (v i a))) a) ∧ (∀ i, ∀ a ∈ Icc α β, HasDerivAt (w i) (Complex.I • pull (speed (r i) (m i) k e) (filled H L) a (w i a)) a) ∧
        ∀ B : W →L[ℂ] W, (∀ i x, Q i (B x) = B (Q i x)) →
          |(∫ a in α..β, f a * ‖B (Ψ a)‖ ^ 2) - ∑ i, ∫ a in α..β, f a / speed (r i) (m i) k e a * (‖B (v i a)‖ ^ 2 + ‖B (w i a)‖ ^ 2)| ≤ C / K * ‖B‖ ^ 2 * ∑ i, (‖v i α‖ ^ 2 + ‖w i α‖ ^ 2) := by
  have cff : ContinuousOn f (Icc α β) := fun a ha => (df a ha).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cff
  obtain ⟨A₁, hA₁⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  choose δ P P₂ M M₁ K₀ δ0 K00 c using fun i => calm ab α0 (pos i) sH sL
  let b : I → ℝ := fun i => |Twohistories.blur (δ i) (P i) (P₂ i) (M i) (M₁ i) (speed (r i) (m i) k e α) (β - α) (P i / δ i * β - P i / δ i * α) A A₁|
  refine ⟨∑ i, b i, 1 + ∑ i, K₀ i, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (K00 i).le; linarith, fun K hK Ψ G o => ?_⟩
  have q := fun i => c i K (by
    have := Finset.single_le_sum (fun i _ => (K00 i).le) (Finset.mem_univ i) (f := K₀)
    linarith)
  have K0 : 0 < K := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (K00 i).le
    linarith
  have t := fun i => own_universe s qH qL o i (pos i)
  choose v v0 hv using fun i => goes (δ0 i) (q i).low H L (-1) (growing K (speed (r i) (m i) k e) (phase (r i) (m i) k e α) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α)
  choose w w0 hw using fun i => goes (δ0 i) (q i).low H L 1 (shrinking K (speed (r i) (m i) k e) (phase (r i) (m i) k e α) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α)
  have hv' : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (v i) (-(Complex.I • pull (speed (r i) (m i) k e) (filled H L) a (v i a))) a := fun i a ha => (hv i a ha).congr_deriv (by rw [neg_one_mul, neg_smul])
  have hw' : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (w i) (Complex.I • pull (speed (r i) (m i) k e) (filled H L) a (w i a)) a := fun i a ha => (hw i a ha).congr_deriv (by rw [one_mul])
  refine ⟨v, w, v0, w0, hv', hw', fun B qB => ?_⟩
  have each := fun i => Twohistories.mixture ab (q i) (t i) B df cf hA hA₁ (v0 i) (w0 i) (hv' i) (hw' i)
  have cΨ : ContinuousOn Ψ (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (o.slope a ha).continuousAt.continuousWithinAt
  have split : ∫ a in α..β, f a * ‖B (Ψ a)‖ ^ 2 = ∑ i, ∫ a in α..β, f a * ‖B (Q i (Ψ a))‖ ^ 2 := by
    have ints : ∀ i ∈ (Finset.univ : Finset I), IntervalIntegrable (fun a => f a * ‖B (Q i (Ψ a))‖ ^ 2) volume α β := fun i _ =>
      ((by rwa [uIcc_of_le ab.le] : ContinuousOn f (uIcc α β)).mul (((B.continuous.comp (Q i).continuous).comp_continuousOn cΨ).norm.pow 2)).intervalIntegrable
    rw [← intervalIntegral.integral_finset_sum ints]
    congr 1
    funext a
    rw [no_superposition s B qB, Finset.mul_sum]
  rw [split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (each i).trans ?_
  have wi : weight (growing K (speed (r i) (m i) k e) (phase (r i) (m i) k e α) (fun a => Q i (Ψ a)) (fun a => Q i (G a))) (shrinking K (speed (r i) (m i) k e) (phase (r i) (m i) k e α) (fun a => Q i (Ψ a)) (fun a => Q i (G a))) α = ‖v i α‖ ^ 2 + ‖w i α‖ ^ 2 := by rw [v0 i, w0 i, weight]
  rw [wi]
  have le : Twohistories.blur (δ i) (P i) (P₂ i) (M i) (M₁ i) (speed (r i) (m i) k e α) (β - α) (P i / δ i * β - P i / δ i * α) A A₁ ≤ ∑ i, b i :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ i) (f := b))
  gcongr

/-- **At the same size a body is older in the universe that contains less.** The function that is integrated is the time that passes for a body at rest in one step of the size. So the amount of matter and the age of a clock belong together. -/
theorem older {r m k e r' m' k' e' : ℝ} (ab : α < β) (α0 : 0 ≤ α) (pos : ∀ a ∈ Icc α β, 0 < friedmann r m k e a) (less : ∀ a ∈ Icc α β, friedmann r m k e a < friedmann r' m' k' e' a) :
    ∫ a in α..β, a / speed r' m' k' e' a < ∫ a in α..β, a / speed r m k e a := by
  have sp : ∀ a ∈ Icc α β, 0 < speed r m k e a := fun a ha => Real.sqrt_pos.mpr (pos a ha)
  have lt : ∀ a ∈ Icc α β, speed r m k e a < speed r' m' k' e' a := fun a ha => Real.sqrt_lt_sqrt (pos a ha).le (less a ha)
  have sm : ∀ a ∈ Icc α β, a / speed r' m' k' e' a ≤ a / speed r m k e a := fun a ha => div_le_div_of_nonneg_left (α0.trans ha.1) (sp a ha) (lt a ha).le
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ab (continuousOn_id.div (speed_cont _ _ _ _).continuousOn fun a ha => ((sp a ha).trans (lt a ha)).ne') (continuousOn_id.div (speed_cont _ _ _ _).continuousOn fun a ha => (sp a ha).ne')
    (fun a ha => sm a (Ioc_subset_Icc_self ha)) ⟨β, right_mem_Icc.mpr ab.le, div_lt_div_of_pos_left (α0.trans_lt ab) (sp β (right_mem_Icc.mpr ab.le)) (lt β (right_mem_Icc.mpr ab.le))⟩

#print axioms own_universe
#print axioms no_superposition
#print axioms any_amount
#print axioms older
end Amounts
