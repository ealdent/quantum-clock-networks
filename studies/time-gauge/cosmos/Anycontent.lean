import Amounts

/- **In every state, for every content whose energy depends smoothly on the size, and for every gravity with amounts that never change.**

`Everyage` and `Amounts` are about bodies at rest and light in a space that is the same in all directions. Here the energy `h a` of the content can be any smooth function of the size `a`, and each amount `i` can have any smooth `p i` above zero. The amounts can belong to matter and light, or to gravity itself.

**What is proved** (`any_content`). `Ψ` is any solution of the equation without time (`Wide`). For each amount it has an expanding and a contracting part. Each of them follows Schrödinger's equation, `i v' = (h / p) v` in the size, up to an error of the order `1 / K`. Questions about the content that do not ask for the amount find a mixture of all these parts (`Timely`). The number in the error does not depend on the state or on `K`.

`Weakwaves` uses this for waves of gravity, and `Threesizes` for a space that is stretched differently in its three directions.

What this does not show. The energies are bounded for each size, and the energies must not change the amounts. The size is still one number for all of space. `Manysizes` has one for each place. -/
namespace Anycontent
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Everyuniverse Everyage Amounts Topology

variable {α β : ℝ}

/-- A function that is continuous between two sizes is the slope of another one there. -/
theorem road (ab : α ≤ β) {g : ℝ → ℝ} (cg : ContinuousOn g (Icc α β)) : ∃ σ : ℝ → ℝ, σ α = 0 ∧ ∀ a ∈ Icc α β, HasDerivAt σ (g a) a := by
  have c : Continuous (IccExtend ab ((Icc α β).restrict g)) := (continuousOn_iff_continuous_restrict.mp cg).Icc_extend'
  refine ⟨fun a => ∫ s in α..a, IccExtend ab ((Icc α β).restrict g) s, intervalIntegral.integral_same, fun a ha => ?_⟩
  have := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable α a) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  rwa [IccExtend_of_mem ab _ ha] at this

/-- The square root of a function with two slopes has two slopes, as long as the function is above zero. -/
theorem root {u u₁ u₂ : ℝ → ℝ} (pos : ∀ a ∈ Icc α β, 0 < u a) (du : ∀ a ∈ Icc α β, HasDerivAt u (u₁ a) a) (du₁ : ∀ a ∈ Icc α β, HasDerivAt u₁ (u₂ a) a) (cu₂ : ContinuousOn u₂ (Icc α β)) :
    ∃ p₁ p₂ : ℝ → ℝ, (∀ a ∈ Icc α β, HasDerivAt (fun a => √(u a)) (p₁ a) a) ∧ (∀ a ∈ Icc α β, HasDerivAt p₁ (p₂ a) a) ∧ ContinuousOn p₂ (Icc α β) := by
  have d : ∀ a ∈ Icc α β, HasDerivAt (fun a => √(u a)) (u₁ a / (2 * √(u a))) a := fun a ha => (du a ha).sqrt (pos a ha).ne'
  have n : ∀ a ∈ Icc α β, 2 * √(u a) ≠ 0 := fun a ha => by have := Real.sqrt_pos.mpr (pos a ha); positivity
  have cu₁ : ContinuousOn u₁ (Icc α β) := fun a ha => (du₁ a ha).continuousAt.continuousWithinAt
  have cp : ContinuousOn (fun a => √(u a)) (Icc α β) := fun a ha => (d a ha).continuousAt.continuousWithinAt
  have c2 := (continuousOn_const (c := (2 : ℝ))).mul cp
  refine ⟨fun a => u₁ a / (2 * √(u a)), fun a => (u₂ a * (2 * √(u a)) - u₁ a * (2 * (u₁ a / (2 * √(u a))))) / (2 * √(u a)) ^ 2, d, fun a ha => (du₁ a ha).div ((d a ha).const_mul 2) (n a ha), ?_⟩
  exact ((cu₂.mul c2).sub (cu₁.mul (continuousOn_const.mul (cu₁.div c2 n)))).div (c2.pow 2) fun a ha => pow_ne_zero 2 (n a ha)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Schrödinger's equation has a solution for every start, if the energy changes continuously with the size. -/
theorem goes_any (ab : α ≤ β) {A : ℝ → W →L[ℂ] W} (cA : ContinuousOn A (Icc α β)) (x : W) : ∃ v : ℝ → W, v α = x ∧ ∀ a ∈ Icc α β, HasDerivAt v (A a (v a)) a := by
  have c : Continuous (IccExtend ab ((Icc α β).restrict A)) := (continuousOn_iff_continuous_restrict.mp cA).Icc_extend'
  obtain ⟨f, f0, hf⟩ := Solve.exists_start (A := fun t => (IccExtend ab ((Icc α β).restrict A) (t + α)).restrictScalars ℝ) (fun y => (c.comp (continuous_id.add continuous_const)).clm_apply continuous_const) x
  refine ⟨fun a => f (a - α), by simp [f0], fun a ha => ((hf (a - α)).comp_sub_const a α).congr_deriv ?_⟩
  show IccExtend ab ((Icc α β).restrict A) (a - α + α) (f (a - α)) = _
  rw [sub_add_cancel, IccExtend_of_mem ab _ ha]
  rfl

/-- **Every smooth gravity and every smooth content meets all conditions**, as soon as `K` is large enough. -/
theorem calm_any (ab : α < β) {p p₁ p₂ σ : ℝ → ℝ} {h h₁ : ℝ → W →L[ℂ] W} (pos : ∀ a ∈ Icc α β, 0 < p a) (dp : ∀ a ∈ Icc α β, HasDerivAt p (p₁ a) a) (dp₁ : ∀ a ∈ Icc α β, HasDerivAt p₁ (p₂ a) a) (cp₂ : ContinuousOn p₂ (Icc α β))
    (dσ : ∀ a ∈ Icc α β, HasDerivAt σ (p a) a) (self : ∀ a ∈ Icc α β, adjoint (h a) = h a) (dh : ∀ a ∈ Icc α β, HasDerivAt h (h₁ a) a) (ch₁ : ContinuousOn h₁ (Icc α β)) :
    ∃ δ P P₂ M M₁ K₀ : ℝ, 0 < δ ∧ 0 < K₀ ∧ ∀ K, K₀ ≤ K → Calm K p p₁ p₂ σ (fun a => P / δ * a) (fun _ => P / δ) h h₁ α β δ P P₂ M M₁ := by
  have ne := nonempty_Icc.mpr ab.le
  have cp : ContinuousOn p (Icc α β) := fun a ha => (dp a ha).continuousAt.continuousWithinAt
  have cp₁ : ContinuousOn p₁ (Icc α β) := fun a ha => (dp₁ a ha).continuousAt.continuousWithinAt
  have ch : ContinuousOn h (Icc α β) := fun a ha => (dh a ha).continuousAt.continuousWithinAt
  obtain ⟨b, hb, low⟩ := isCompact_Icc.exists_isMinOn ne cp
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn cp₁
  obtain ⟨P₂, hP₂⟩ := isCompact_Icc.exists_bound_of_continuousOn cp₂
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ch
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn ch₁
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = p b := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ pos b hb
  have P0 : 0 ≤ P := (norm_nonneg _).trans (hP b hb)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM b hb)
  have M10 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ b hb)
  have T0 : 0 < β - α := sub_pos.mpr ab
  refine ⟨δ, P, P₂, M, M₁, (4 * M + 4 * M₁ * (β - α) + 1) / δ ^ 2, δ0, by positivity, fun K hK => ?_⟩
  have big := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp hK
  have n1 : 0 ≤ 4 * M₁ * (β - α) := by positivity
  exact {
    K0 := lt_of_lt_of_le (by positivity) hK
    δ0 := δ0
    low := fun a ha => hδ ▸ low ha
    dp := dp
    dp₁ := dp₁
    hP := hP
    hP₂ := hP₂
    dσ := dσ
    dl := fun a _ => by simpa using (hasDerivAt_id a).const_mul (P / δ)
    hl := fun a ha => (hP a ha).trans (by
      have := mul_le_mul_of_nonneg_left (hδ ▸ low ha : δ ≤ p a) (by positivity : 0 ≤ P / δ)
      rwa [div_mul_cancel₀ _ δ0.ne'] at this)
    self := self
    dh := dh
    hM := hM
    hM₁ := hM₁
    big := by linarith
    big₁ := by linarith }

variable {I : Type*} [Fintype I] [DecidableEq I] {Q : I → W →L[ℂ] W} {K : ℝ} {p p₁ p₂ : I → ℝ → ℝ} {h h₁ : ℝ → W →L[ℂ] W} {Ψ G : ℝ → W}

/-- **The equation without time of a universe with amounts that never change.** The amounts are numbered by `i`. They can belong to matter, to light, or to gravity itself. Each of them has its own `p i`. The content has the energy `h a` at the size `a`. The state can be spread over the amounts without limit. -/
structure Wide (K : ℝ) (p : I → ℝ → ℝ) (Q : I → W →L[ℂ] W) (h : ℝ → W →L[ℂ] W) (α β : ℝ) (Ψ G : ℝ → W) : Prop where
  slope : ∀ a ∈ Icc α β, HasDerivAt Ψ (G a) a
  law : ∀ a ∈ Icc α β, HasDerivAt G (-((K ^ 2 : ℝ) • ∑ i, p i a ^ 2 • Q i (Ψ a) + (2 * K : ℝ) • h a (Ψ a))) a

/-- The part of the state with one amount is exactly a state without time of a universe with this amount. -/
theorem own (s : Sorted Q) (qh : ∀ i, ∀ a ∈ Icc α β, ∀ x, Q i (h a x) = h a (Q i x)) (o : Wide K p Q h α β Ψ G) (i : I) :
    Timeless K (p i) h α β (fun a => Q i (Ψ a)) (fun a => Q i (G a)) where
  slope a ha := Smoothstory.through ((Q i).restrictScalars ℝ) (o.slope a ha)
  law a ha := (Smoothstory.through ((Q i).restrictScalars ℝ) (o.law a ha)).congr_deriv (by
    have sm : ∀ (c : ℝ) (x : W), Q i (c • x) = c • Q i x := fun c x => by rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    show Q i _ = _
    rw [map_neg, map_add, sm, sm, map_sum]
    have one : ∑ j, Q i (p j a ^ 2 • Q j (Ψ a)) = p i a ^ 2 • Q i (Ψ a) := by
      simp only [sm, s.once, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [one, qh i a ha, smul_smul])

/-- What the theorem says about one state: every part follows Schrödinger's equation, and questions find a mixture. -/
structure Timely (K C : ℝ) (p σ : I → ℝ → ℝ) (Q : I → W →L[ℂ] W) (h : ℝ → W →L[ℂ] W) (f : ℝ → ℝ) (α β : ℝ) (Ψ G : ℝ → W) (v w : I → ℝ → W) : Prop where
  up : ∀ i, v i α = growing K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α
  down : ∀ i, w i α = shrinking K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α
  law_up : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (v i) (-(Complex.I • pull (p i) h a (v i a))) a
  law_down : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (w i) (Complex.I • pull (p i) h a (w i a)) a
  near_up : ∀ i, ∀ a ∈ Icc α β, ‖growing K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) a - v i a‖ ^ 2 ≤ C / K ^ 2 * (‖v i α‖ ^ 2 + ‖w i α‖ ^ 2)
  near_down : ∀ i, ∀ a ∈ Icc α β, ‖shrinking K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) a - w i a‖ ^ 2 ≤ C / K ^ 2 * (‖v i α‖ ^ 2 + ‖w i α‖ ^ 2)
  mixed : ∀ B : W →L[ℂ] W, (∀ i x, Q i (B x) = B (Q i x)) →
    |(∫ a in α..β, f a * ‖B (Ψ a)‖ ^ 2) - ∑ i, ∫ a in α..β, f a / p i a * (‖B (v i a)‖ ^ 2 + ‖B (w i a)‖ ^ 2)| ≤ C / K * ‖B‖ ^ 2 * ∑ i, (‖v i α‖ ^ 2 + ‖w i α‖ ^ 2)

/-- **In every state, for every content whose energy depends smoothly on the size, and for every gravity with amounts that never change.** -/
theorem any_content (ab : α < β) (pos : ∀ i, ∀ a ∈ Icc α β, 0 < p i a) (dp : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (p i) (p₁ i a) a) (dp₁ : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (p₁ i) (p₂ i a) a) (cp₂ : ∀ i, ContinuousOn (p₂ i) (Icc α β))
    (self : ∀ a ∈ Icc α β, adjoint (h a) = h a) (dh : ∀ a ∈ Icc α β, HasDerivAt h (h₁ a) a) (ch₁ : ContinuousOn h₁ (Icc α β)) (s : Sorted Q) (qh : ∀ i, ∀ a ∈ Icc α β, ∀ x, Q i (h a x) = h a (Q i x))
    {f f₁ : ℝ → ℝ} (df : ∀ a ∈ Icc α β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc α β)) :
    ∃ σ : I → ℝ → ℝ, (∀ i, σ i α = 0) ∧ (∀ i, ∀ a ∈ Icc α β, HasDerivAt (σ i) (p i a) a) ∧
      ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Wide K p Q h α β Ψ G → ∃ v w : I → ℝ → W, Timely K C p σ Q h f α β Ψ G v w := by
  have cp : ∀ i, ContinuousOn (p i) (Icc α β) := fun i a ha => (dp i a ha).continuousAt.continuousWithinAt
  have ch : ContinuousOn h (Icc α β) := fun a ha => (dh a ha).continuousAt.continuousWithinAt
  have cff : ContinuousOn f (Icc α β) := fun a ha => (df a ha).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cff
  obtain ⟨A₁, hA₁⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  choose σ σ0 dσ using fun i => road ab.le (cp i)
  choose δ P P₂ M M₁ K₀ δ0 K00 c using fun i => calm_any ab (pos i) (dp i) (dp₁ i) (cp₂ i) (dσ i) self dh ch₁
  let b : I → ℝ := fun i => |Twohistories.blur (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i α) (β - α) (P i / δ i * β - P i / δ i * α) A A₁|
  let d : I → ℝ := fun i => |number (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i α) (β - α) (P i / δ i * β - P i / δ i * α)|
  have b0 : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => abs_nonneg _
  have d0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => abs_nonneg _
  have s0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (K00 i).le
  refine ⟨σ, σ0, dσ, ∑ i, b i + ∑ i, d i, 1 + ∑ i, K₀ i, by linarith, fun K hK Ψ G o => ?_⟩
  have q := fun i => c i K (by
    have := Finset.single_le_sum (fun i _ => (K00 i).le) (Finset.mem_univ i) (f := K₀)
    linarith)
  have K0 : 0 < K := by linarith
  have t := fun i => own s qh o i
  have cpull : ∀ i, ContinuousOn (pull (p i) h) (Icc α β) := fun i => ((cp i).inv₀ fun a ha => (pos i a ha).ne').smul ch
  choose v v0 hv using fun i => goes_any ab.le ((cpull i).const_smul (-Complex.I)) (growing K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α)
  choose w w0 hw using fun i => goes_any ab.le ((cpull i).const_smul Complex.I) (shrinking K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a)) α)
  have hv' : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (v i) (-(Complex.I • pull (p i) h a (v i a))) a := fun i a ha => (hv i a ha).congr_deriv (by rw [ContinuousLinearMap.smul_apply, neg_smul])
  have hw' : ∀ i, ∀ a ∈ Icc α β, HasDerivAt (w i) (Complex.I • pull (p i) h a (w i a)) a := fun i a ha => (hw i a ha).congr_deriv (by rw [ContinuousLinearMap.smul_apply])
  have wi : ∀ i, weight (growing K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a))) (shrinking K (p i) (σ i) (fun a => Q i (Ψ a)) (fun a => Q i (G a))) α = ‖v i α‖ ^ 2 + ‖w i α‖ ^ 2 := fun i => by rw [v0 i, w0 i, weight]
  have dle : ∀ i, number (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i α) (β - α) (P i / δ i * β - P i / δ i * α) ≤ ∑ i, b i + ∑ i, d i := fun i => by
    have := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ i) (f := d))
    linarith
  have ble : ∀ i, Twohistories.blur (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i α) (β - α) (P i / δ i * β - P i / δ i * α) A A₁ ≤ ∑ i, b i + ∑ i, d i := fun i => by
    have := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ i) (f := b))
    linarith
  refine ⟨v, w, v0, w0, hv', hw', fun i a ha => ?_, fun i a ha => ?_, fun B qB => ?_⟩
  · refine (expands ab (q i) (t i) (v0 i) (hv' i) ha).trans ?_
    rw [wi]
    have := dle i
    gcongr
  · refine (contracts ab (q i) (t i) (w0 i) (hw' i) ha).trans ?_
    rw [wi]
    have := dle i
    gcongr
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
  rw [wi]
  have := ble i
  gcongr

#print axioms road
#print axioms root
#print axioms goes_any
#print axioms calm_any
#print axioms own
#print axioms any_content
end Anycontent
