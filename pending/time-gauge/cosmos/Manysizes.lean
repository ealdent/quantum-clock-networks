import Anycontent
import Mathlib.Analysis.Normed.Lp.PiLp

/- **One equation without time for each place, and one time for each place.**

General relativity does not have one equation without time. It has one for each place in space. Here space has finitely many places `i`, each with its own size `a i`, its own matter (and so its own `p i`) and its own content `h i`. The state `Ψ (a 1, …, a N)` has to obey one equation for each place (`Places`). The places do not act on each other through space. In relativity this is the lowest order if everything changes slowly from place to place.

**What is proved.** Every solution is a sum of `2 ^ N` parts, one for each choice of places that expand and places that contract (`part`). Let `φ` start like these parts and obey Schrödinger's equation in the size of *each* place (`Fingers`). Then all parts together differ from `φ` by at most `∏ (1 + c i) - 1` times the weight of the state (`every_place`). Each `c i` is a number over `K i`. So for `N` places the error is about the sum of the errors of the places.

So the content is not a function of one time. It is a function of one time for each place. The equations for `φ` are those that Tomonaga (1946) and Schwinger (1948) wrote for a field on any surface in space and time, for finitely many places. Here they are not put in. They come out of the equations without time.

**Why it works.** Seen from one place, with the other sizes fixed, the state obeys the equation with one size (`one_place`), and `Everysize` can be used. Then one place after the other is moved from its first size to the last one (`move`).

What this does not show. Nothing goes from place to place: no light, no waves of gravity, no matter. So clocks at two places can never be compared in this model. It describes places so large that no signal passes between them, larger than the part of space that can be seen from one point. Five of the six numbers that say how space is stretched at each place are left out, and so are the equations of relativity for the momentum at each place. The energies at different places must not disturb each other for solutions to exist for every start. That they exist then is shown in `Manystates`. If a fixed volume is cut into `N` equal places, each has the action `K / N`, and the bound grows like `N² C / K`. So nothing follows for infinitely many places. -/
namespace Manysizes
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Twohistories Everyuniverse Anycontent Topology Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The sizes `a` lie between the first ones `α` and the last ones `β` at every place. -/
def Inside (α β a : ι → ℝ) : Prop := ∀ i, a i ∈ Icc (α i) (β i)

omit [Fintype ι] in
/-- One size can be changed. -/
theorem Inside.update {α β a : ι → ℝ} (ha : Inside α β a) {i : ι} {t : ℝ} (ht : t ∈ Icc (α i) (β i)) : Inside α β (update a i t) := fun j => by
  rcases eq_or_ne j i with rfl | n
  · rwa [update_self]
  · rw [update_of_ne n]; exact ha j

/-- **One equation without time for each place.** `X S a` is the slope of the state in the sizes of all places `i` with `S i = true`. So the state itself is `X` for no place. At the place `i` gravity has the action `K i` and its own `p i`, and the content there has the energy `h i`. -/
structure Places (K : ι → ℝ) (p : ι → ℝ → ℝ) (h : ι → ℝ → W →L[ℂ] W) (α β : ι → ℝ) (X : (ι → Bool) → (ι → ℝ) → W) : Prop where
  slope : ∀ i S, S i = false → ∀ a, Inside α β a → HasDerivAt (fun t => X S (update a i t)) (X (update S i true) a) (a i)
  law : ∀ i S, S i = false → ∀ a, Inside α β a → HasDerivAt (fun t => X (update S i true) (update a i t)) (-((K i ^ 2 * p i (a i) ^ 2 : ℝ) • X S a + (2 * K i : ℝ) • h i (a i) (X S a))) (a i)

/-- The number in front of the state (`s = false`) or of its slope (`s = true`) in the growing part (`e = true`) or the shrinking part (`e = false`) at one place. -/
noncomputable def share (K : ℝ) (p σ : ℝ → ℝ) (e s : Bool) (t : ℝ) : ℂ :=
  turn (K * (if e then σ t else -σ t)) * (1 / 2) * (if s then (if e then Complex.I * ((K * √(p t))⁻¹ : ℝ) else -(Complex.I * ((K * √(p t))⁻¹ : ℝ))) else (√(p t) : ℂ))

/-- **The part of the state in which the places with `e i = true` expand and the other ones contract.** -/
noncomputable def part (K : ι → ℝ) (p σ : ι → ℝ → ℝ) (X : (ι → Bool) → (ι → ℝ) → W) (e : ι → Bool) (a : ι → ℝ) : W := ∑ S : ι → Bool, (∏ i, share (K i) (p i) (σ i) (e i) (S i) (a i)) • X S a

/-- A sum over all choices is a sum over the choices at the other places and the two at the place `i`. -/
theorem pair_up {M : Type*} [AddCommMonoid M] (i : ι) (f : (ι → Bool) → M) : ∑ S, f S = ∑ S ∈ Finset.univ.filter (fun S : ι → Bool => S i = false), (f S + f (update S i true)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : ι → Bool => S i = false) f]
  congr 1
  refine (Finset.sum_bij' (fun S _ => update S i true) (fun S _ => update S i false) ?_ ?_ ?_ ?_ ?_).symm
  · intro S _; simp
  · intro S _; simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    show update (update S i _) i _ = S
    rw [update_idem, ← hS, update_eq_self]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hS
    show update (update S i _) i _ = S
    rw [update_idem, ← hS, update_eq_self]
  · intro S _; rfl

variable {K : ι → ℝ} {p σ : ι → ℝ → ℝ} {h : ι → ℝ → W →L[ℂ] W} {α β : ι → ℝ} {X : (ι → Bool) → (ι → ℝ) → W}

/-- The state seen from the place `i`, with the choices `e` at the other places. With `s = true` it is the slope. -/
noncomputable def from_place (K : ι → ℝ) (p σ : ι → ℝ → ℝ) (X : (ι → Bool) → (ι → ℝ) → W) (i : ι) (e : ι → Bool) (a : ι → ℝ) (s : Bool) (t : ℝ) : W :=
  ∑ S ∈ Finset.univ.filter (fun S : ι → Bool => S i = false), (∏ j ∈ Finset.univ.erase i, share (K j) (p j) (σ j) (e j) (S j) (a j)) • X (if s then update S i true else S) (update a i t)

omit [Fintype ι] in
/-- `Places.slope` at any size of the place `i`. -/
theorem slope_at (o : Places K p h α β X) {a : ι → ℝ} (ha : Inside α β a) {i : ι} {S : ι → Bool} (hS : S i = false) {t : ℝ} (ht : t ∈ Icc (α i) (β i)) : HasDerivAt (fun s => X S (update a i s)) (X (update S i true) (update a i t)) t := by
  have := o.slope i S hS (update a i t) (ha.update ht)
  simpa only [update_idem, update_self] using this

omit [Fintype ι] in
/-- `Places.law` at any size of the place `i`. -/
theorem law_at (o : Places K p h α β X) {a : ι → ℝ} (ha : Inside α β a) {i : ι} {S : ι → Bool} (hS : S i = false) {t : ℝ} (ht : t ∈ Icc (α i) (β i)) :
    HasDerivAt (fun s => X (update S i true) (update a i s)) (-((K i ^ 2 * p i t ^ 2 : ℝ) • X S (update a i t) + (2 * K i : ℝ) • h i t (X S (update a i t)))) t := by
  have := o.law i S hS (update a i t) (ha.update ht)
  simpa only [update_idem, update_self] using this

/-- The slope of a sum over some choices. -/
theorem sum_slopes {J : Type*} (A : Finset J) {F : J → ℝ → W} {F' : J → W} {u : ℝ} (d : ∀ i ∈ A, HasDerivAt (F i) (F' i) u) : HasDerivAt (fun u => ∑ i ∈ A, F i u) (∑ i ∈ A, F' i) u := by
  refine (HasDerivAt.sum d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  rw [Finset.sum_apply]

/-- **Seen from one place, the state obeys the equation with one size.** -/
theorem one_place (o : Places K p h α β X) {a : ι → ℝ} (ha : Inside α β a) (i : ι) (e : ι → Bool) : Timeless (K i) (p i) (h i) (α i) (β i) (from_place K p σ X i e a false) (from_place K p σ X i e a true) where
  slope t ht := sum_slopes _ fun S hS => by
    simpa using (slope_at o ha (Finset.mem_filter.mp hS).2 ht).const_smul (∏ j ∈ Finset.univ.erase i, share (K j) (p j) (σ j) (e j) (S j) (a j))
  law t ht := (sum_slopes _ fun S hS => by
    simpa using (law_at o ha (Finset.mem_filter.mp hS).2 ht).const_smul (∏ j ∈ Finset.univ.erase i, share (K j) (p j) (σ j) (e j) (S j) (a j))).congr_deriv (by
      simp only [from_place, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Bool.false_eq_true, if_false]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← neg_add, add_comm, smul_comm _ (K i ^ 2 * p i t ^ 2 : ℝ), smul_comm _ (2 * K i : ℝ)])

/-- The numbers of all places are the number of the place `i` times the ones of the other places. -/
theorem share_out (i : ι) (e S : ι → Bool) (s : Bool) (a : ι → ℝ) (t : ℝ) : ∏ j, share (K j) (p j) (σ j) (e j) (update S i s j) (update a i t j) = share (K i) (p i) (σ i) (e i) s t * ∏ j ∈ Finset.univ.erase i, share (K j) (p j) (σ j) (e j) (S j) (a j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self, update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The part is the growing or the shrinking part as seen from any one place. -/
theorem part_from (i : ι) (e : ι → Bool) (a : ι → ℝ) (t : ℝ) : part K p σ X e (update a i t) = if e i then growing (K i) (p i) (σ i) (from_place K p σ X i e a false) (from_place K p σ X i e a true) t else shrinking (K i) (p i) (σ i) (from_place K p σ X i e a false) (from_place K p σ X i e a true) t := by
  have step : part K p σ X e (update a i t) = share (K i) (p i) (σ i) (e i) false t • from_place K p σ X i e a false t + share (K i) (p i) (σ i) (e i) true t • from_place K p σ X i e a true t := by
    rw [part, pair_up i, from_place, from_place, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have s0 : S = update S i false := by
      rw [← (Finset.mem_filter.mp hS).2, update_eq_self]
    have e1 := share_out (K := K) (p := p) (σ := σ) i e S false a t
    rw [← s0] at e1
    rw [e1, share_out, smul_smul, smul_smul]
    simp
  rw [step]
  cases e i
  · simp only [share, shrinking, Bool.false_eq_true, if_false, if_true]
    module
  · simp only [share, growing, Bool.false_eq_true, if_false, if_true]
    module

/-- What is seen from one place does not depend on the choice at this place. -/
theorem from_same (i : ι) (e : ι → Bool) (b : Bool) (a : ι → ℝ) (s : Bool) : from_place K p σ X i (update e i b) a s = from_place K p σ X i e a s := by
  funext t
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **The content at many times at once.** At each place the content goes on with the time of this place. In the part `e` the places with `e i = true` expand, and the time goes forward there. At the other places it goes the other way. These are the equations of Tomonaga and Schwinger for finitely many places. -/
structure Fingers (p : ι → ℝ → ℝ) (h : ι → ℝ → W →L[ℂ] W) (α β : ι → ℝ) (φ : (ι → Bool) → (ι → ℝ) → W) : Prop where
  law : ∀ i e a, Inside α β a → HasDerivAt (fun t => φ e (update a i t)) ((if e i then -Complex.I else Complex.I) • pull (p i) (h i) (a i) (φ e a)) (a i)

variable [CompleteSpace W] {p₁ p₂ l l₁ : ι → ℝ → ℝ} {h₁ : ι → ℝ → W →L[ℂ] W} {δ P P₂ M M₁ : ι → ℝ} {φ : (ι → Bool) → (ι → ℝ) → W}

/-- One step at one place, for one part: the part follows an exact solution `v`. -/
theorem moved {i : ι} (ab : α i < β i) (q : Calm (K i) (p i) (p₁ i) (p₂ i) (σ i) (l i) (l₁ i) (h i) (h₁ i) (α i) (β i) (δ i) (P i) (P₂ i) (M i) (M₁ i)) (o : Places K p h α β X) (f : Fingers p h α β φ) {a : ι → ℝ} (ha : Inside α β a) (first : a i = α i) {t : ℝ} (ht : t ∈ Icc (α i) (β i)) (e : ι → Bool) :
    ∃ v : W, ‖part K p σ X e (update a i t) - v‖ ^ 2 ≤ number (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i (α i)) (β i - α i) (l i (β i) - l i (α i)) / K i ^ 2 * (‖part K p σ X (update e i true) a‖ ^ 2 + ‖part K p σ X (update e i false) a‖ ^ 2) ∧
      ‖v‖ = ‖part K p σ X e a‖ ∧ ‖v - φ e (update a i t)‖ = ‖part K p σ X e a - φ e a‖ := by
  have back : update a i (α i) = a := by rw [← first, update_eq_self]
  have g1 : growing (K i) (p i) (σ i) (from_place K p σ X i e a false) (from_place K p σ X i e a true) (α i) = part K p σ X (update e i true) a := by
    have := part_from (K := K) (p := p) (σ := σ) (X := X) i (update e i true) a (α i)
    rw [back, update_self, if_pos rfl, from_same, from_same] at this
    exact this.symm
  have g2 : shrinking (K i) (p i) (σ i) (from_place K p σ X i e a false) (from_place K p σ X i e a true) (α i) = part K p σ X (update e i false) a := by
    have := part_from (K := K) (p := p) (σ := σ) (X := X) i (update e i false) a (α i)
    rw [back, update_self, if_neg Bool.false_ne_true, from_same, from_same] at this
    exact this.symm
  have wt : weight (growing (K i) (p i) (σ i) (from_place K p σ X i e a false) (from_place K p σ X i e a true)) (shrinking (K i) (p i) (σ i) (from_place K p σ X i e a false) (from_place K p σ X i e a true)) (α i) = ‖part K p σ X (update e i true) a‖ ^ 2 + ‖part K p σ X (update e i false) a‖ ^ 2 := by rw [weight, g1, g2]
  have cpull : ContinuousOn (pull (p i) (h i)) (Icc (α i) (β i)) := (ContinuousOn.inv₀ (fun a ha => (q.dp a ha).continuousAt.continuousWithinAt) fun a ha => (q.pos ha).ne').smul fun a ha => (q.dh a ha).continuousAt.continuousWithinAt
  have sp : ∀ a ∈ Icc (α i) (β i), adjoint (pull (p i) (h i) a) = pull (p i) (h i) a := fun _ h => pull_self q h
  have first' : α i ∈ Icc (α i) (β i) := left_mem_Icc.mpr ab.le
  have dφ : ∀ s ∈ Icc (α i) (β i), HasDerivAt (fun t => φ e (update a i t)) ((if e i then -Complex.I else Complex.I) • pull (p i) (h i) s (φ e (update a i s))) s := fun s hs => by
    have := f.law i e (update a i s) (ha.update hs)
    simpa only [update_idem, update_self] using this
  cases hi : e i
  · have me : update e i false = e := by rw [← hi, update_eq_self]
    obtain ⟨v, v0, hv⟩ := goes_any ab.le (cpull.const_smul Complex.I) (part K p σ X e a)
    have hv' : ∀ s ∈ Icc (α i) (β i), HasDerivAt v (Complex.I • pull (p i) (h i) s (v s)) s := hv
    have turnk : ∀ s ∈ Icc (α i) (β i), adjoint (-pull (p i) (h i) s) = -pull (p i) (h i) s := fun s hs => by rw [map_neg, sp s hs]
    refine ⟨v t, ?_, ?_, ?_⟩
    · have := contracts ab q (one_place o ha i e) (v := v) (by rw [v0, g2, me]) hv' ht
      rw [wt] at this
      rwa [part_from, hi, if_neg Bool.false_ne_true]
    · rw [same_norm (k := fun s => -pull (p i) (h i) s) turnk (fun s hs => (hv' s hs).congr_deriv (by rw [ContinuousLinearMap.neg_apply, smul_neg, neg_neg])) ht, v0]
    · have := same_norm (k := fun s => -pull (p i) (h i) s) turnk (v := fun s => v s - φ e (update a i s)) (fun s hs => ((hv' s hs).sub (dφ s hs)).congr_deriv (by rw [hi, if_neg Bool.false_ne_true, ContinuousLinearMap.neg_apply, smul_neg, neg_neg, map_sub, smul_sub])) ht
      simp only [back, v0] at this
      exact this
  · have me : update e i true = e := by rw [← hi, update_eq_self]
    obtain ⟨v, v0, hv⟩ := goes_any ab.le (cpull.const_smul (-Complex.I)) (part K p σ X e a)
    have hv' : ∀ s ∈ Icc (α i) (β i), HasDerivAt v (-(Complex.I • pull (p i) (h i) s (v s))) s := fun s hs => (hv s hs).congr_deriv (by rw [ContinuousLinearMap.smul_apply, neg_smul])
    refine ⟨v t, ?_, ?_, ?_⟩
    · have := expands ab q (one_place o ha i e) (v := v) (by rw [v0, g1, me]) hv' ht
      rw [wt] at this
      rwa [part_from, hi, if_pos rfl]
    · rw [same_norm sp hv' ht, v0]
    · have := same_norm sp (v := fun s => v s - φ e (update a i s)) (fun s hs => ((hv' s hs).sub (dφ s hs)).congr_deriv (by rw [hi, if_pos rfl, map_sub, smul_sub, neg_smul]; abel)) ht
      simp only [back, v0] at this
      exact this

/-- All parts together, as one vector. Its length is the weight of the state. -/
noncomputable def whole (K : ι → ℝ) (p σ : ι → ℝ → ℝ) (X : (ι → Bool) → (ι → ℝ) → W) (a : ι → ℝ) : PiLp 2 fun _ : ι → Bool => W := WithLp.toLp 2 fun e => part K p σ X e a

/-- All exact parts together. -/
noncomputable def exact_whole (φ : (ι → Bool) → (ι → ℝ) → W) (a : ι → ℝ) : PiLp 2 fun _ : ι → Bool => W := WithLp.toLp 2 fun e => φ e a

/-- A sum over all choices, with one place set both ways, is twice the sum. -/
theorem twice (i : ι) (F : (ι → Bool) → ℝ) : ∑ e, (F (update e i true) + F (update e i false)) = 2 * ∑ e, F e := by
  rw [pair_up i, pair_up i F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have s0 : update e i false = e := by rw [← (Finset.mem_filter.mp he).2, update_eq_self]
  rw [update_idem, update_idem, s0]
  ring

/-- **One step at one place, for all parts together.** -/
theorem move {i : ι} (ab : α i < β i) (q : Calm (K i) (p i) (p₁ i) (p₂ i) (σ i) (l i) (l₁ i) (h i) (h₁ i) (α i) (β i) (δ i) (P i) (P₂ i) (M i) (M₁ i)) (o : Places K p h α β X) (f : Fingers p h α β φ) {a : ι → ℝ} (ha : Inside α β a) (first : a i = α i) {t : ℝ} (ht : t ∈ Icc (α i) (β i)) {c : ℝ} (c0 : 0 ≤ c)
    (hc : 2 * (number (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i (α i)) (β i - α i) (l i (β i) - l i (α i)) / K i ^ 2) ≤ c ^ 2) :
    ‖whole K p σ X (update a i t)‖ ≤ (1 + c) * ‖whole K p σ X a‖ ∧ ‖whole K p σ X (update a i t) - exact_whole φ (update a i t)‖ ≤ ‖whole K p σ X a - exact_whole φ a‖ + c * ‖whole K p σ X a‖ := by
  choose v v1 v2 v3 using fun e => moved ab q o f ha first ht e
  obtain ⟨u, hu⟩ : ∃ u : PiLp 2 fun _ : ι → Bool => W, ∀ e, u e = v e := ⟨WithLp.toLp 2 v, fun _ => rfl⟩
  have n1 : ‖whole K p σ X (update a i t) - u‖ ≤ c * ‖whole K p σ X a‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have s := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => v1 e
    rw [← Finset.mul_sum, twice i fun e => ‖part K p σ X e a‖ ^ 2] at s
    have n0 : 0 ≤ ∑ e, ‖part K p σ X e a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right hc n0
    calc ∑ e, ‖(whole K p σ X (update a i t) - u) e‖ ^ 2 = ∑ e, ‖part K p σ X e (update a i t) - v e‖ ^ 2 := Finset.sum_congr rfl fun e _ => by rw [PiLp.sub_apply, hu]; rfl
      _ ≤ _ := s
      _ ≤ c ^ 2 * ∑ e, ‖part K p σ X e a‖ ^ 2 := by linarith
  have n2 : ‖u‖ = ‖whole K p σ X a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun e _ => by rw [hu, v2]; rfl
  have n3 : ‖u - exact_whole φ (update a i t)‖ = ‖whole K p σ X a - exact_whole φ a‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun e _ => by
      rw [PiLp.sub_apply, PiLp.sub_apply, hu]
      exact congrArg (· ^ 2) (v3 e)
  constructor
  · calc ‖whole K p σ X (update a i t)‖ = ‖(whole K p σ X (update a i t) - u) + u‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by rw [n2]; linarith
  · calc ‖whole K p σ X (update a i t) - exact_whole φ (update a i t)‖ = ‖(whole K p σ X (update a i t) - u) + (u - exact_whole φ (update a i t))‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by rw [n3]; linarith

/-- **In every state each place has its own time.** `X` is any state that obeys one equation without time for each place. `φ` obeys Schrödinger's equation in the size of each place and starts like the parts of the state. At all sizes all parts together differ from `φ` by at most `∏ (1 + c i) - 1` times the weight of the state, where `c i` is a number over `K i`. -/
theorem every_place (ab : ∀ i, α i < β i) (q : ∀ i, Calm (K i) (p i) (p₁ i) (p₂ i) (σ i) (l i) (l₁ i) (h i) (h₁ i) (α i) (β i) (δ i) (P i) (P₂ i) (M i) (M₁ i)) (o : Places K p h α β X) (f : Fingers p h α β φ) (start : ∀ e, φ e α = part K p σ X e α) {c : ι → ℝ} (c0 : ∀ i, 0 ≤ c i)
    (hc : ∀ i, 2 * (number (δ i) (P i) (P₂ i) (M i) (M₁ i) (p i (α i)) (β i - α i) (l i (β i) - l i (α i)) / K i ^ 2) ≤ c i ^ 2) {a : ι → ℝ} (ha : Inside α β a) :
    ‖whole K p σ X a - exact_whole φ a‖ ≤ (∏ i, (1 + c i) - 1) * ‖whole K p σ X α‖ := by
  have all : ∀ T : Finset ι, ‖whole K p σ X (T.piecewise a α)‖ ≤ (∏ i ∈ T, (1 + c i)) * ‖whole K p σ X α‖ ∧ ‖whole K p σ X (T.piecewise a α) - exact_whole φ (T.piecewise a α)‖ ≤ (∏ i ∈ T, (1 + c i) - 1) * ‖whole K p σ X α‖ := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty, Finset.prod_empty, one_mul, sub_self, zero_mul]
      refine ⟨le_rfl, le_of_eq ?_⟩
      have : exact_whole φ α = whole K p σ X α := by rw [exact_whole, whole]; exact congrArg _ (funext start)
      rw [this, sub_self, norm_zero]
    | insert i T hi ih =>
      have inside : Inside α β (T.piecewise a α) := fun j => by
        by_cases hj : j ∈ T
        · rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact ha j
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact left_mem_Icc.mpr (ab j).le
      obtain ⟨m1, m2⟩ := move (ab i) (q i) o f inside (Finset.piecewise_eq_of_notMem _ _ _ hi) (ha i) (c0 i) (hc i)
      rw [Finset.piecewise_insert, Finset.prod_insert hi]
      have n0 := norm_nonneg (whole K p σ X (T.piecewise a α))
      have c1 := c0 i
      constructor
      · refine m1.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.1 (by positivity)
      · refine m2.trans ?_
        have := mul_le_mul_of_nonneg_left ih.1 c1
        linarith [ih.2]
  have := (all Finset.univ).2
  rwa [Finset.piecewise_univ] at this

#print axioms Inside.update
#print axioms pair_up
#print axioms slope_at
#print axioms law_at
#print axioms sum_slopes
#print axioms one_place
#print axioms share_out
#print axioms part_from
#print axioms from_same
#print axioms moved
#print axioms twice
#print axioms move
#print axioms every_place
end Manysizes
