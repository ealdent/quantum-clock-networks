import Wholestory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/- **States that obey the equation without time of every place.**

`Wholestory.places_time` is about states that obey one equation without time for each place. This file shows that there are such states if the places do not act on one another. There is one heavy variable for each place, and one piece of content at each place with finitely many levels. The coefficients in the equation of a place depend only on the variable of this place.

**What is proved.**
1. For each place and each level take a solution of the equation of this place in one variable. Multiply the solutions of all places, and add such products with any amplitudes. The sum solves the equation of every place at once (`product_state`), also in the weak form (`product_obeys`). The amplitudes can entangle the places.
2. If the coefficients are smooth and the metrics are not zero, there are such solutions for every `K` that is not zero, with any value and any slope at one point (`exists_states`, and `exists_part` for coefficients on intervals). So there are states that obey all the equations and are not zero.
3. Along every history, for any lapses, such a state contains a time for each place. The piece of content at the place `x` gets the phase `∫ N x * energy`, with the lapse of this place (`places_contain`). The error is the one of `Wholestory.places_time`.
4. In an example with constant coefficients everything can be estimated (`places_example`). The states are plane waves with any amplitudes. They do not depend on the lapses. The answer at the start is not zero, and the error is at most `D / √K` times this answer. `D` does not depend on `K` or on the amplitudes. If the lapses do not change too fast, there is a history for every start and every length (`places_lapses`). `two_places` is the case of two places with numbers and constant lapses.

**What this does not show.** The places do not act on one another. That all the equations hold together is easy here, because each equation is about its own variable. In relativity this is the limit in which the places lose contact with each other, as is expected near a singularity. For places that act on one another on a lattice it is open whether there are such states, and nothing here helps with that. In the example the potential and the energies are constant, and `K` has to be large enough for the energies (`2 |e| ≤ K P²`). The radius `R` of the packet has to be small enough for the energies (`narrow_exists` shows that there is such a radius). The number `D` depends on the history and on the lapses. In `places_contain` the error is absolute: it is not shown for general coefficients that the answer is not small. -/
namespace Placestates
open scoped InnerProductSpace Interval
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Historywave Anylaw Anyhistory Anyevolution Anypart Anylapse Anygoes Strongweak

/-! ### Part A. One variable for each place -/

/-- **The equation of one place**, given by what stands in it. All of it depends on the one heavy variable of this place. `level a` is the energy of the content of this place in its level `a`. -/
structure Place (S : Type*) where
  /-- The metric. -/
  metric : ℝ → ℝ
  /-- The shift. -/
  shift : ℝ → ℝ
  /-- The factor of the single slope. -/
  single : ℝ → ℝ
  /-- The term without a slope and with `K⁻²`. -/
  rest : ℝ → ℝ
  /-- The term without a slope and with `i K⁻¹`. -/
  loss : ℝ → ℝ
  /-- The potential. -/
  V : ℝ → ℝ
  /-- The energies of the levels. -/
  level : S → ℝ → ℝ

/-- The coefficients are smooth enough on `I`. -/
structure Place.Fine {S : Type*} (c : Place S) (I : Set ℝ) (n : ℕ) : Prop where
  metric : ContDiffOn ℝ (n + 3 : ℕ) c.metric I
  shift : ContDiffOn ℝ (n + 3 : ℕ) c.shift I
  single : ContDiffOn ℝ (n + 2 : ℕ) c.single I
  rest : ContDiffOn ℝ (n + 1 : ℕ) c.rest I
  loss : ContDiffOn ℝ (n + 1 : ℕ) c.loss I
  V : ContDiffOn ℝ (n + 3 : ℕ) c.V I
  level : ∀ a, ContDiffOn ℝ (n + 1 : ℕ) (c.level a) I

/-- **The equation of one place for the content in the level `a`**, an equation for a function `u` of one variable with the slopes `u₁` and `u₂`. If only the metric, the potential and the level are not zero, it reads `K⁻² g u'' = V u + 2 K⁻¹ e u`. -/
structure Place.Solves {S : Type*} (c : Place S) (I : Set ℝ) (K : ℝ) (a : S) (u u₁ u₂ : ℝ → ℂ) : Prop where
  cont₂ : ContinuousOn u₂ I
  slope : ∀ t ∈ I, HasDerivAt u (u₁ t) t
  slope₁ : ∀ t ∈ I, HasDerivAt u₁ (u₂ t) t
  equation : ∀ t ∈ I, (K : ℂ)⁻¹ ^ 2 * (c.metric t * u₂ t) + 2 * Complex.I * (K : ℂ)⁻¹ * (c.shift t * u₁ t) + (K : ℂ)⁻¹ ^ 2 * (c.single t * u₁ t)
      + ((K : ℂ)⁻¹ ^ 2 * c.rest t + Complex.I * (K : ℂ)⁻¹ * c.loss t) * u t = c.V t * u t + 2 * (K : ℂ)⁻¹ * (c.level a t * u t)

variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **The content**: one piece at each place. A state of it has an amplitude for every choice `b` of a level at each place. -/
abbrev Content (S : X → Type*) [∀ x, Fintype (S x)] := EuclideanSpace ℂ (∀ x, S x)

/-- The part of the content in which each place `x` is in the level `b x`. -/
noncomputable def only (b : ∀ x, S x) : Content S →L[ℂ] Content S := (EuclideanSpace.proj b : Content S →L[ℂ] ℂ).smulRight (EuclideanSpace.single b 1)

/-- The energy that has the value `f b` if each place `x` is in the level `b x`. -/
noncomputable def levels (f : (∀ x, S x) → ℝ) : Content S →L[ℂ] Content S := ∑ b, f b • only b

theorem levels_at (f : (∀ x, S x) → ℝ) (v : Content S) (b : ∀ x, S x) : levels f v b = f b * v b := by
  have : ∀ b', (f b' • only b' v) b = if b = b' then f b * v b else 0 := fun b' => by
    by_cases h : b = b'
    · subst h; simp [only]
    · simp [only, h]
  rw [levels, ContinuousLinearMap.sum_apply]
  have e : (∑ b', (f b' • only b') v) b = ∑ b', (f b' • only b' v) b := by
    have := map_sum (EuclideanSpace.proj b : Content S →L[ℂ] ℂ) (fun b' => (f b' • only b') v) Finset.univ
    exact this
  rw [e, Finset.sum_congr rfl fun b' _ => this b']
  simp

/-- The energy of levels is self-adjoint. -/
theorem levels_self (f : (∀ x, S x) → ℝ) (u v : Content S) : ⟪levels f u, v⟫_ℂ = ⟪u, levels f v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [levels_at, levels_at]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- **The equation without time of the place `x`** for the whole universe. Its coefficients depend only on the variable of this place, and it has slopes only along this variable. -/
noncomputable def law (C : ∀ x, Place (S x)) (x : X) : Law X (Content S) :=
  weak (fun q i j => if i = x then if j = x then (C x).metric (q x) else 0 else 0) (fun q i => if i = x then (C x).shift (q x) else 0) (fun q i => if i = x then (C x).single (q x) else 0)
    (fun q => (C x).rest (q x)) (fun q => (C x).loss (q x)) (fun q => (C x).V (q x)) fun q => levels fun b => (C x).level (b x) (q x)

/-- All variables are in their own sets. -/
def box (I : X → Set ℝ) : Set (X → ℝ) := {q | ∀ x, q x ∈ I x}

omit [DecidableEq X] in
theorem box_open {I : X → Set ℝ} (Io : ∀ x, IsOpen (I x)) : IsOpen (box I) := by
  have : box I = univ.pi I := by ext q; simp [box]
  rw [this]
  exact isOpen_set_pi finite_univ fun x _ => Io x

theorem fine {C : ∀ x, Place (S x)} {I : X → Set ℝ} {n : ℕ} (o : ∀ x, (C x).Fine (I x) n) (x : X) :
    Fine (box I) n (fun q i j => if i = x then if j = x then (C x).metric (q x) else 0 else 0) (fun q i => if i = x then (C x).shift (q x) else 0) (fun q i => if i = x then (C x).single (q x) else 0)
      (fun q => (C x).rest (q x)) (fun q => (C x).loss (q x)) (fun q => (C x).V (q x)) fun q => levels (S := S) fun b => (C x).level (b x) (q x) := by
  have pull : ∀ {m : WithTop ℕ∞} {f : ℝ → ℝ}, ContDiffOn ℝ m f (I x) → ContDiffOn ℝ m (fun q : X → ℝ => f (q x)) (box I) := fun h => h.comp (contDiff_apply ℝ ℝ x).contDiffOn fun q hq => hq x
  refine ⟨fun i j => ?_, fun _ _ i j => ?_, fun i => ?_, fun i => ?_, pull (o x).rest, pull (o x).loss, pull (o x).V, ?_⟩
  · by_cases hi : i = x
    · by_cases hj : j = x
      · simpa only [hi, hj, if_true] using pull (o x).metric
      · simpa only [hj, if_false, ite_self] using contDiffOn_const
    · simpa only [hi, if_false] using contDiffOn_const
  · by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj]
  · by_cases hi : i = x
    · simpa only [hi, if_true] using pull (o x).shift
    · simpa only [hi, if_false] using contDiffOn_const
  · by_cases hi : i = x
    · simpa only [hi, if_true] using pull (o x).single
    · simpa only [hi, if_false] using contDiffOn_const
  · unfold levels
    exact ContDiffOn.sum fun b _ => (pull ((o x).level (b x))).smul contDiffOn_const

/-! ### Part B. Products -/

/-- A product of functions, one of each variable. -/
noncomputable def product (f : X → ℝ → ℂ) (q : X → ℝ) : ℂ := ∏ x, f x (q x)

theorem product_split (f : X → ℝ → ℂ) (i : X) (q : X → ℝ) : product f q = f i (q i) * ∏ x ∈ Finset.univ.erase i, f x (q x) := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem product_update (f : X → ℝ → ℂ) (i : X) (g : ℝ → ℂ) (q : X → ℝ) : product (update f i g) q = g (q i) * ∏ x ∈ Finset.univ.erase i, f x (q x) := by
  rw [product_split _ i, update_self]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]

/-- The slope of a product along the variable of the place `i`. -/
theorem product_slope {I : X → Set ℝ} {f : X → ℝ → ℂ} {g : ℝ → ℂ} {i : X} (d : ∀ t ∈ I i, HasDerivAt (f i) (g t) t) : SlopeOn (box I) (along i) (product f) (product (update f i g)) := fun q hq => by
  rw [product_update]
  have e : ∀ t : ℝ, product f (q + t • along i) = f i (q i + t) * ∏ x ∈ Finset.univ.erase i, f x (q x) := fun t => by
    rw [product_split _ i]
    congr 1
    · simp [along_self]
    · exact Finset.prod_congr rfl fun x hx => by simp [along_other (Finset.ne_of_mem_erase hx)]
  simp only [e]
  refine HasDerivAt.mul_const ?_ _
  have := (hasDerivAt_id (0 : ℝ)).const_add (q i)
  have h := d (q i) (hq i)
  rw [← add_zero (q i)] at h
  simpa using h.scomp (0 : ℝ) this

omit [DecidableEq X] in
theorem product_cont {I : X → Set ℝ} {f : X → ℝ → ℂ} (c : ∀ x, ContinuousOn (f x) (I x)) : ContinuousOn (product f) (box I) :=
  continuousOn_finset_prod _ fun x _ => (c x).comp (continuous_apply x).continuousOn fun _ hq => hq x

/-- **The product states and their sums.** If each place `x` is in the level `b x`, the wave is the product of the functions `u x (b x)`, one of each variable. The amplitudes `α` are free and can entangle the places. -/
noncomputable def state (α : (∀ x, S x) → ℂ) (u : ∀ x, S x → ℝ → ℂ) (q : X → ℝ) : Content S := ∑ b, (α b * ∏ x, u x (b x) (q x)) • EuclideanSpace.single b (1 : ℂ)

/-- The same with any product in each part. -/
noncomputable def sums (α : (∀ x, S x) → ℂ) (f : (∀ x, S x) → X → ℝ → ℂ) (q : X → ℝ) : Content S := ∑ b, (α b * product (f b) q) • EuclideanSpace.single b (1 : ℂ)

theorem sums_at (α : (∀ x, S x) → ℂ) (f : (∀ x, S x) → X → ℝ → ℂ) (q : X → ℝ) (b : ∀ x, S x) : sums α f q b = α b * product (f b) q := by
  have e : sums α f q b = ∑ b', ((α b' * product (f b') q) • EuclideanSpace.single b' (1 : ℂ) : Content S) b :=
    map_sum (EuclideanSpace.proj b : Content S →L[ℂ] ℂ) (fun b' => (α b' * product (f b') q) • EuclideanSpace.single b' (1 : ℂ)) Finset.univ
  rw [e, Finset.sum_eq_single b (fun b' _ h => by simp [h.symm]) fun h => absurd (Finset.mem_univ b) h]
  simp

theorem state_at (α : (∀ x, S x) → ℂ) (u : ∀ x, S x → ℝ → ℂ) (q : X → ℝ) (b : ∀ x, S x) : state α u q b = α b * ∏ x, u x (b x) (q x) := sums_at α (fun b x => u x (b x)) q b

theorem sums_slope {I : X → Set ℝ} (α : (∀ x, S x) → ℂ) {f : (∀ x, S x) → X → ℝ → ℂ} {g : (∀ x, S x) → ℝ → ℂ} {i : X} (d : ∀ b, ∀ t ∈ I i, HasDerivAt (f b i) (g b t) t) :
    SlopeOn (box I) (along i) (sums α f) (sums α fun b => update (f b) i (g b)) := fun q hq =>
  HasDerivAt.fun_sum fun b _ => ((product_slope (d b) q hq).const_mul (α b)).smul_const _

theorem sums_cont {I : X → Set ℝ} (α : (∀ x, S x) → ℂ) {f : (∀ x, S x) → X → ℝ → ℂ} (c : ∀ b x, ContinuousOn (f b x) (I x)) : ContinuousOn (sums α f) (box I) :=
  continuousOn_finset_sum _ fun b _ => (continuousOn_const.mul (product_cont (c b))).smul continuousOn_const

/-- The second slopes of a product: twice along `i`, or along `i` and along another variable. -/
noncomputable def second (u u₁ u₂ : ∀ x, S x → ℝ → ℂ) (i j : X) (b : ∀ x, S x) : X → ℝ → ℂ := update (update (fun x => u x (b x)) i (u₁ i (b i))) j (if j = i then u₂ j (b j) else u₁ j (b j))

/-- **A product of solutions solves the equation of every place.** For each place `x` and each level `a` let `u x a` solve the equation of this place in one variable. Then for any amplitudes `α` the state `∑ b, α b ∏ x, u x (b x) (q x)` solves the usual equation of every place at once. -/
theorem product_state {C : ∀ x, Place (S x)} {I : X → Set ℝ} {K : ℝ} {u u₁ u₂ : ∀ x, S x → ℝ → ℂ} (so : ∀ x a, (C x).Solves (I x) K a (u x a) (u₁ x a) (u₂ x a)) (α : (∀ x, S x) → ℂ) (x : X) :
    Solves (box I) K (fun q i j => if i = x then if j = x then (C x).metric (q x) else 0 else 0) (fun q i => if i = x then (C x).shift (q x) else 0) (fun q i => if i = x then (C x).single (q x) else 0)
      (fun q => (C x).rest (q x)) (fun q => (C x).loss (q x)) (fun q => (C x).V (q x)) (fun q => levels fun b => (C x).level (b x) (q x))
      (state α u) (fun i => sums α fun b => update (fun x => u x (b x)) i (u₁ i (b i))) fun i j => sums α (second u u₁ u₂ i j) := by
  have c : ∀ x a, ContinuousOn (u x a) (I x) := fun x a t ht => ((so x a).slope t ht).continuousAt.continuousWithinAt
  have c₁ : ∀ x a, ContinuousOn (u₁ x a) (I x) := fun x a t ht => ((so x a).slope₁ t ht).continuousAt.continuousWithinAt
  have cu : ∀ {f : X → ℝ → ℂ} {i : X} {g : ℝ → ℂ}, (∀ y, ContinuousOn (f y) (I y)) → ContinuousOn g (I i) → ∀ y, ContinuousOn (update f i g y) (I y) := fun {f i g} hf hg y => by
    by_cases h : y = i
    · subst h; rwa [update_self]
    · rw [update_of_ne h]; exact hf y
  have two : ∀ (i j : X) (b : ∀ x, S x), ContinuousOn (if j = i then u₂ j (b j) else u₁ j (b j)) (I j) := fun i j b => by
    split_ifs
    exacts [(so j (b j)).cont₂, c₁ j (b j)]
  refine ⟨sums_cont α fun b y => c y (b y), fun i => sums_cont α fun b => cu (fun y => c y (b y)) (c₁ i (b i)), fun i j => sums_cont α fun b => cu (cu (fun y => c y (b y)) (c₁ i (b i))) (two i j b),
    fun i => sums_slope α fun b t ht => (so i (b i)).slope t ht, fun i j => sums_slope α fun b t ht => ?_, fun q hq => ?_⟩
  · by_cases h : j = i
    · subst h
      rw [update_self, if_pos rfl]
      exact (so j (b j)).slope₁ t ht
    · rw [update_of_ne h, if_neg h]
      exact (so j (b j)).slope t ht
  · have e := fun b : ∀ x, S x => (so x (b x)).equation (q x) (hq x)
    ext b
    have s2 : product (second u u₁ u₂ x x b) q = u₂ x (b x) (q x) * ∏ y ∈ Finset.univ.erase x, u y (b y) (q y) := by
      rw [second, update_idem, if_pos rfl, product_update]
    have s0 : ∏ y, u y (b y) (q y) = u x (b x) (q x) * ∏ y ∈ Finset.univ.erase x, u y (b y) (q y) := product_split (fun y => u y (b y)) x q
    simp only [PiLp.add_apply, PiLp.smul_apply, levels_at, smul_eq_mul, state_at, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, apply_ite Complex.ofReal, Complex.ofReal_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, sums_at, product_update, s2, s0]
    linear_combination (α b * ∏ y ∈ Finset.univ.erase x, u y (b y) (q y)) * e b

/-- The same for the equations in their weak form: **a product of solutions obeys the equation without time of every place** in every compact set of the variables. -/
theorem product_obeys {C : ∀ x, Place (S x)} {I : X → Set ℝ} (Io : ∀ x, IsOpen (I x)) {n : ℕ} (o : ∀ x, (C x).Fine (I x) n) {K : ℝ} {u u₁ u₂ : ∀ x, S x → ℝ → ℂ} (so : ∀ x a, (C x).Solves (I x) K a (u x a) (u₁ x a) (u₂ x a)) (α : (∀ x, S x) → ℂ)
    {k : Set (X → ℝ)} (kc : IsCompact k) (kU : k ⊆ box I) (x : X) : Obeys (law C x) K k (state α u) :=
  strong_weak (box_open Io) kc kU (fine o x).fit (product_state so α x)

/-! ### Part C. There are such states -/

/-- The equation of one place has a solution on the whole line with any value and any slope at one point, if its coefficients are continuous and the metric is not zero. -/
theorem one_line {S : Type*} {c : Place S} {a : S} (cg : Continuous c.metric) (cb : Continuous c.shift) (ca : Continuous c.single) (cr : Continuous c.rest) (cd : Continuous c.loss) (cV : Continuous c.V) (ce : Continuous (c.level a)) (g0 : ∀ t, c.metric t ≠ 0)
    {K : ℝ} (K0 : K ≠ 0) (t₀ : ℝ) (y z : ℂ) : ∃ u u₁ u₂ : ℝ → ℂ, c.Solves univ K a u u₁ u₂ ∧ u t₀ = y ∧ u₁ t₀ = z := by
  have Kc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0
  have gc : ∀ t, (c.metric t : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.mpr (g0 t)
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℂ, m = fun t => ((K : ℂ) ^ 2 * c.V t + 2 * K * c.level a t - c.rest t - Complex.I * K * c.loss t) / c.metric t := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ → ℂ, l = fun t => -(c.single t + 2 * Complex.I * K * c.shift t) / c.metric t := ⟨_, rfl⟩
  have cm : Continuous m := by
    rw [hm]
    exact Continuous.div (by fun_prop) (by fun_prop) gc
  have cl : Continuous l := by
    rw [hl]
    exact Continuous.div (by fun_prop) (by fun_prop) gc
  obtain ⟨w, w0, dw⟩ := Solve.exists_at (X := ℂ × ℂ) (A := fun t => ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (m t • ContinuousLinearMap.fst ℂ ℂ ℂ + l t • ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ) (fun v => by
    show Continuous fun t => (v.2, m t * v.1 + l t * v.2)
    fun_prop) t₀ (y, z)
  have d₁ : ∀ t, HasDerivAt (fun t => (w t).1) (w t).2 t := fun t => (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (dw t)
  have d₂ : ∀ t, HasDerivAt (fun t => (w t).2) (m t * (w t).1 + l t * (w t).2) t := fun t => (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (dw t)
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  refine ⟨fun t => (w t).1, fun t => (w t).2, fun t => m t * (w t).1 + l t * (w t).2, ⟨by fun_prop, fun t _ => d₁ t, fun t _ => d₂ t, fun t _ => ?_⟩, congrArg Prod.fst w0, congrArg Prod.snd w0⟩
  have gt := gc t
  simp only [hm, hl]
  field_simp
  ring

/-- The same between `α` and `β`, if the coefficients are continuous on `[α, β]` and the metric is not zero there. -/
theorem one_part {S : Type*} {c : Place S} {I : Set ℝ} {n : ℕ} (o : c.Fine I n) {α β : ℝ} (sub : Icc α β ⊆ I) (g0 : ∀ t ∈ Icc α β, c.metric t ≠ 0) (a : S)
    {K : ℝ} (K0 : K ≠ 0) {t₀ : ℝ} (ht : t₀ ∈ Ioo α β) (y z : ℂ) : ∃ u u₁ u₂ : ℝ → ℂ, c.Solves (Ioo α β) K a u u₁ u₂ ∧ u t₀ = y ∧ u₁ t₀ = z := by
  have le : α ≤ β := (ht.1.trans ht.2).le
  have ext : ∀ {f : ℝ → ℝ}, ContinuousOn f I → Continuous fun t => f (projIcc α β le t) := fun {f} cf => ((continuousOn_iff_continuous_restrict.mp (cf.mono sub)).comp continuous_projIcc)
  let c' : Place S := ⟨fun t => c.metric (projIcc α β le t), fun t => c.shift (projIcc α β le t), fun t => c.single (projIcc α β le t), fun t => c.rest (projIcc α β le t), fun t => c.loss (projIcc α β le t), fun t => c.V (projIcc α β le t), fun b t => c.level b (projIcc α β le t)⟩
  obtain ⟨u, u₁, u₂, so, h⟩ := one_line (c := c') (a := a) (ext o.metric.continuousOn) (ext o.shift.continuousOn) (ext o.single.continuousOn) (ext o.rest.continuousOn) (ext o.loss.continuousOn) (ext o.V.continuousOn) (ext (o.level a).continuousOn)
    (fun t => g0 _ (projIcc α β le t).2) K0 t₀ y z
  refine ⟨u, u₁, u₂, ⟨so.cont₂.mono (subset_univ _), fun t _ => so.slope t trivial, fun t _ => so.slope₁ t trivial, fun t ht => ?_⟩, h⟩
  have := so.equation t trivial
  have e : ((projIcc α β le t : Icc α β) : ℝ) = t := by rw [projIcc_of_mem le (Ioo_subset_Icc_self ht)]
  simpa only [c', e] using this


/-- **There are states that obey the equations of all places.** The coefficients are smooth on the whole line and the metric of each place is never zero. Take any number `K` that is not zero, any point `τ`, any values `y` and slopes `z` there, and any amplitudes `α`. Then there are functions `u x a` of one variable with these values and slopes, and the state made of them obeys the equation of every place at once in every bounded set. If some amplitude is not zero and the values are not zero, the state is not zero. -/
theorem exists_states {C : ∀ x, Place (S x)} {n : ℕ} (o : ∀ x, (C x).Fine univ n) (g0 : ∀ x t, (C x).metric t ≠ 0) {K : ℝ} (K0 : K ≠ 0) (τ : X → ℝ) (y z : ∀ x, S x → ℂ) :
    ∃ u u₁ u₂ : ∀ x, S x → ℝ → ℂ, (∀ x a, (C x).Solves univ K a (u x a) (u₁ x a) (u₂ x a)) ∧ (∀ x a, u x a (τ x) = y x a ∧ u₁ x a (τ x) = z x a)
      ∧ ∀ α : (∀ x, S x) → ℂ, Continuous (state α u) ∧ (∀ k, IsCompact k → ∀ x, Obeys (law C x) K k (state α u)) ∧ ((∃ b, α b ≠ 0) → (∀ x a, y x a ≠ 0) → state α u τ ≠ 0) := by
  have c : ∀ {m : WithTop ℕ∞} {f : ℝ → ℝ}, ContDiffOn ℝ m f univ → Continuous f := fun h => continuousOn_univ.mp h.continuousOn
  choose u u₁ u₂ so start using fun x a => one_line (c := C x) (a := a) (c (o x).metric) (c (o x).shift) (c (o x).single) (c (o x).rest) (c (o x).loss) (c (o x).V) (c ((o x).level a)) (g0 x) K0 (τ x) (y x a) (z x a)
  have all : (univ : Set (X → ℝ)) ⊆ box fun _ => univ := fun _ _ _ => trivial
  refine ⟨u, u₁, u₂, so, start, fun α => ⟨continuousOn_univ.mp ?_, fun k kc x => product_obeys (I := fun _ => univ) (fun _ => isOpen_univ) o so α kc ((subset_univ k).trans all) x, fun ⟨b, hb⟩ hy h => ?_⟩⟩
  · by_cases h : Nonempty X
    · obtain ⟨x⟩ := h
      exact (product_state (I := fun _ => univ) so α x).cont.mono all
    · have := not_nonempty_iff.mp h
      exact (continuous_of_discreteTopology (f := state α u)).continuousOn
  · have := state_at α u τ b
    rw [h] at this
    simp only [PiLp.zero_apply, (start _ _).1] at this
    exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun x _ => hy x (b x)) this.symm

/-- **The same for coefficients on intervals.** The coefficients of the place `x` are smooth on `I x`, and the metric is not zero on a closed interval `[lo x, hi x]` inside `I x`. Then there are solutions between `lo x` and `hi x` with any values and slopes at one point, and the states made of them obey the equation of every place in every compact set between these bounds. -/
theorem exists_part {C : ∀ x, Place (S x)} {I : X → Set ℝ} {n : ℕ} (o : ∀ x, (C x).Fine (I x) n) {lo hi : X → ℝ} (sub : ∀ x, Icc (lo x) (hi x) ⊆ I x) (g0 : ∀ x, ∀ t ∈ Icc (lo x) (hi x), (C x).metric t ≠ 0) {K : ℝ} (K0 : K ≠ 0) {τ : X → ℝ} (hτ : ∀ x, τ x ∈ Ioo (lo x) (hi x)) (y z : ∀ x, S x → ℂ) :
    ∃ u u₁ u₂ : ∀ x, S x → ℝ → ℂ, (∀ x a, (C x).Solves (Ioo (lo x) (hi x)) K a (u x a) (u₁ x a) (u₂ x a)) ∧ (∀ x a, u x a (τ x) = y x a ∧ u₁ x a (τ x) = z x a)
      ∧ ∀ α : (∀ x, S x) → ℂ, (∀ k, IsCompact k → k ⊆ box (fun x => Ioo (lo x) (hi x)) → ∀ x, Obeys (law C x) K k (state α u)) ∧ ((∃ b, α b ≠ 0) → (∀ x a, y x a ≠ 0) → state α u τ ≠ 0) := by
  choose u u₁ u₂ so start using fun x a => one_part (o x) (sub x) (g0 x) a K0 (hτ x) (y x a) (z x a)
  have part : ∀ x, (C x).Fine (Ioo (lo x) (hi x)) n := fun x => by
    have s := Ioo_subset_Icc_self.trans (sub x)
    exact ⟨(o x).metric.mono s, (o x).shift.mono s, (o x).single.mono s, (o x).rest.mono s, (o x).loss.mono s, (o x).V.mono s, fun a => ((o x).level a).mono s⟩
  refine ⟨u, u₁, u₂, so, start, fun α => ⟨fun k kc kU x => product_obeys (fun _ => isOpen_Ioo) part so α kc kU x, fun ⟨b, hb⟩ hy h => ?_⟩⟩
  have := state_at α u τ b
  rw [h] at this
  simp only [PiLp.zero_apply, (start _ _).1] at this
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun x _ => hy x (b x)) this.symm

/-! ### Part D. What such a state says about the content -/

/-- **The content, older.** The part in which each place `x` is in the level `b x` gets the phase `θ b`. -/
noncomputable def older (θ : (∀ x, S x) → ℝ) (v : Content S) : Content S := WithLp.toLp 2 fun b => Complex.exp (-(Complex.I * θ b)) * v b

omit [∀ x, DecidableEq (S x)] in
/-- Getting older does not change the norm. -/
theorem older_norm (θ : (∀ x, S x) → ℝ) (v : Content S) : ‖older θ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have : Complex.exp (-(Complex.I * θ b)) = Complex.exp ((-θ b : ℝ) * Complex.I) := by congr 1; push_cast; ring
  show ‖Complex.exp (-(Complex.I * θ b)) * v b‖ ^ 2 = _
  rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem older_sum (θ : (∀ x, S x) → ℝ) (v : Content S) : older θ v = ∑ b, (Complex.exp (-(Complex.I * θ b)) * v b) • EuclideanSpace.single b (1 : ℂ) := by
  ext b
  have e : (∑ b', (Complex.exp (-(Complex.I * θ b')) * v b') • EuclideanSpace.single b' (1 : ℂ) : Content S) b = ∑ b', ((Complex.exp (-(Complex.I * θ b')) * v b') • EuclideanSpace.single b' (1 : ℂ) : Content S) b :=
    map_sum (EuclideanSpace.proj b : Content S →L[ℂ] ℂ) (fun b' => (Complex.exp (-(Complex.I * θ b')) * v b') • EuclideanSpace.single b' (1 : ℂ)) Finset.univ
  rw [e, Finset.sum_eq_single b (fun b' _ h => by simp [h.symm]) fun h => absurd (Finset.mem_univ b) h]
  simp [older]

/-- If the phases grow with the energies `f b`, the content obeys Schrödinger's equation. -/
theorem older_moves {θ : ℝ → (∀ x, S x) → ℝ} {f : (∀ x, S x) → ℝ} {s : ℝ} (d : ∀ b, HasDerivAt (fun s => θ s b) (f b) s) (v : Content S) : HasDerivAt (fun s => older (θ s) v) (-(Complex.I • levels f (older (θ s) v))) s := by
  simp only [older_sum (θ _) v]
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => ((((d b).ofReal_comp.const_mul Complex.I).neg.cexp).mul_const (v b)).smul_const (EuclideanSpace.single b (1 : ℂ) : Content S)
  refine h.congr_deriv ?_
  rw [levels, ← older_sum]
  simp only [ContinuousLinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : only b (older (θ s) v) = (Complex.exp (-(Complex.I * θ s b)) * v b) • (EuclideanSpace.single b (1 : ℂ) : Content S) := rfl
  rw [ContinuousLinearMap.smul_apply, this, ← Complex.coe_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1
  simp only [Pi.neg_apply]
  ring

/-- The integral of a quantity that is continuous on `[0, T]` has the quantity as its slope inside, and is continuous up to the ends. -/
theorem adds {T : ℝ} (T0 : 0 ≤ T) {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 T)) : ∃ F : ℝ → ℝ, F 0 = 0 ∧ (∀ s ∈ Icc 0 T, F s = ∫ r in (0 : ℝ)..s, f r) ∧ (∀ s ∈ Icc 0 T, HasDerivAt F (f s) s) := by
  have cr : Continuous fun s => f (projIcc 0 T T0 s) := (continuousOn_iff_continuous_restrict.mp cf).comp continuous_projIcc
  refine ⟨fun s => ∫ r in (0 : ℝ)..s, f (projIcc 0 T T0 r), intervalIntegral.integral_same, fun s hs => intervalIntegral.integral_congr fun r hr => ?_, fun s hs => ?_⟩
  · rw [uIcc_of_le hs.1] at hr
    show f (projIcc 0 T T0 r) = f r
    rw [projIcc_of_mem T0 ⟨hr.1, hr.2.trans hs.2⟩]
  · have := intervalIntegral.integral_hasDerivAt_right (cr.intervalIntegrable 0 s) cr.stronglyMeasurable.stronglyMeasurableAtFilter cr.continuousAt
    rwa [projIcc_of_mem T0 hs] at this

/-- The age of the content at the moment `t` of a history, as a phase for each choice `b` of levels: each place adds the integral of its lapse times its energy. -/
noncomputable def age (C : ∀ x, Place (S x)) (N : X → (X → ℝ) → ℝ) (q₀ : ℝ → X → ℝ) (t : ℝ) (b : ∀ x, S x) : ℝ := ∑ x, ∫ s in (0 : ℝ)..t, N x (q₀ s) * (C x).level (b x) (q₀ s x)

/-- The energies of all places with their lapses add up in each part of the content. -/
theorem levels_sum (r : X → ℝ) (f : X → (∀ x, S x) → ℝ) : ∑ x, r x • levels (S := S) (f x) = levels fun b => ∑ x, r x * f x b := by
  simp only [levels, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_smul.symm

theorem energy_sum (C : ∀ x, Place (S x)) (r : X → ℝ) (q : X → ℝ) : ∑ x, r x • (law C x).energy q = levels fun b => ∑ x, r x * (C x).level (b x) (q x) := levels_sum r fun x b => (C x).level (b x) (q x)

/-- The content that gets older along a history obeys Schrödinger's equation. -/
theorem age_moves {C : ∀ x, Place (S x)} {I : X → Set ℝ} {n : ℕ} (o : ∀ x, (C x).Fine (I x) n) {N : X → (X → ℝ) → ℝ} (cN : ∀ x, ContinuousOn (N x) (box I)) {T : ℝ} (T0 : 0 ≤ T) {q₀ : ℝ → X → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ box I) (v : Content S) :
    ∃ φ : ℝ → Content S, φ 0 = v ∧ (∀ t ∈ Icc 0 T, φ t = older (age C N q₀ t) v) ∧ ∀ s ∈ Icc 0 T, HasDerivAt φ (-(Complex.I • (∑ x, N x (q₀ s) • (law C x).energy (q₀ s)) (φ s))) s := by
  have c : ∀ x (a : S x), ContinuousOn (fun s => N x (q₀ s) * (C x).level a (q₀ s x)) (Icc 0 T) := fun x a =>
    ((cN x).comp cq inside).mul (((o x).level a).continuousOn.comp ((continuous_apply x).comp_continuousOn cq) fun s hs => inside s hs x)
  choose F F0 isF dF using fun x a => adds T0 (c x a)
  refine ⟨fun s => older (fun b => ∑ x, F x (b x) s) v, ?_, fun t ht => ?_, fun s hs => ?_⟩
  · ext b
    simp [older, F0]
  · have same : (fun b : ∀ x, S x => ∑ x, F x (b x) t) = age C N q₀ t := funext fun b => Finset.sum_congr rfl fun x _ => isF x (b x) t ht
    exact congrArg (fun θ => older θ v) same
  · have d : ∀ b : ∀ x, S x, HasDerivAt (fun s => ∑ x, F x (b x) s) (∑ x, N x (q₀ s) * (C x).level (b x) (q₀ s x)) s := fun b => HasDerivAt.fun_sum fun x _ => dF x (b x) s hs
    have m := older_moves (θ := fun s b => ∑ x, F x (b x) s) d v
    exact m.congr_deriv (congrArg (fun H : Content S →L[ℂ] Content S => -(Complex.I • H (older (fun b => ∑ x, F x (b x) s) v))) (energy_sum C (fun x => N x (q₀ s)) (q₀ s)).symm)

/-- **The states made of products contain a time of its own for each place.** The equations of the places have any coefficients that are smooth on open sets `I x` of their variables, and the lapses `N x` are any smooth functions of all the variables. Take any history that Hamilton's equations give for these lapses, and any start width. Then there is a packet along the history with the following property. Take any solutions `u x a` of the equations in one variable and any amplitudes `α`. What the state made of them says about the content changes along the history as `older` says: the piece of content at the place `x`, if it is in the level `a`, gets the phase `∫ N x * level a`, with the integral of the lapse at this place. The error is the one of `Wholestory.places_time`. -/
theorem places_contain {C : ∀ x, Place (S x)} {I : X → Set ℝ} (Io : ∀ x, IsOpen (I x)) {n : ℕ} (o : ∀ x, (C x).Fine (I x) n) {N : X → (X → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (box I))
    {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → X → ℝ} (y : Motion (total fun x => times (law C x) (N x)) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ box I)
    {M₀ : X → X → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ A 0 = 0 ∧ Goes (total fun x => times (law C x) (N x)) T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ box I) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ box I → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ u u₁ u₂ : ∀ x, S x → ℝ → ℂ, (∀ x a, (C x).Solves (I x) K a (u x a) (u₁ x a) (u₂ x a)) → ∀ α : (∀ x, S x) → ℂ,
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List X, l.length ≤ n + 2 → ‖beside K R q₀ p M c A (state α u) s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c (state α u) s ≤ w) →
        ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A (state α u) t - older (age C N q₀ t) (told K R q₀ p M c A (state α u) 0)‖ ≤ D / √K * B + D / √K ^ (n + 1) * w := by
  obtain ⟨M, c, A, M0, c0, -, A0, g, room, h⟩ := Wholestory.places_time (box_open Io) (fun x => weak_smooth (box_open Io) (fine o x)) (fun x q _ u v => levels_self _ u v) sN T0 y inside even₀ wide
  refine ⟨M, c, A, M0, c0, A0, g, room, fun R R0 sub => ?_⟩
  obtain ⟨D, D0, h⟩ := h R R0 sub
  refine ⟨D, D0, fun K K1 u u₁ u₂ so α B B0 hB w hw t ht => ?_⟩
  obtain ⟨φ, φ0, isφ, dφ⟩ := age_moves o (fun x => (sN x).continuousOn) T0 y.cont inside (told K R q₀ p M c A (state α u) 0)
  rw [← isφ t ht]
  by_cases hX : Nonempty X
  · have cΨ : ContinuousOn (state α u) (box I) := (product_state so α hX.some).cont
    exact (h K K1 (state α u) cΨ (fun x => product_obeys Io o so α (Historywave.tube y.cont) sub x) B B0 hB w hw).1 φ (fun s hs => (dφ s hs).continuousAt.continuousWithinAt) (fun s hs => dφ s (Ioo_subset_Icc_self hs)) φ0 t ht
  · have := not_nonempty_iff.mp hX
    exact (h K K1 (state α u) (continuous_of_discreteTopology (f := state α u)).continuousOn (fun x => (hX ⟨x⟩).elim) B B0 hB w hw).1 φ (fun s hs => (dφ s hs).continuousAt.continuousWithinAt) (fun s hs => dφ s (Ioo_subset_Icc_self hs)) φ0 t ht

/-! ### Part E. Histories -/


section path
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The history with the field `F`, built step by step from the start `z`. -/
noncomputable def steps (F : E → E) (z : E) : ℕ → ℝ → E
  | 0 => fun _ => z
  | n + 1 => fun t => z + ∫ s in (0 : ℝ)..t, F (steps F z n s)

omit [CompleteSpace E] in
theorem steps_cont {F : E → E} (cF : Continuous F) (z : E) (n : ℕ) : Continuous (steps F z n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => (cF.comp ih).intervalIntegrable _ _) 0)

theorem steps_deriv {F : E → E} (cF : Continuous F) (z : E) (n : ℕ) (t : ℝ) : HasDerivAt (steps F z (n + 1)) (F (steps F z n t)) t := by
  have c := cF.comp (steps_cont cF z n)
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add z

omit [CompleteSpace E] in
theorem steps_zero (F : E → E) (z : E) (n : ℕ) : steps F z n 0 = z := by
  cases n with
  | zero => rfl
  | succ n => show z + ∫ s in (0 : ℝ)..0, F (steps F z n s) = z; rw [intervalIntegral.integral_same, add_zero]

omit [CompleteSpace E] in
theorem steps_neg (F : E → E) (z : E) (n : ℕ) : ∀ t, steps F z n (-t) = steps (fun y => -F y) z n t := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    show z + ∫ s in (0 : ℝ)..-t, F (steps F z n s) = z + ∫ s in (0 : ℝ)..t, -F (steps (fun y => -F y) z n s)
    have : (fun s => -F (steps (fun y => -F y) z n s)) = fun s => -(fun r => F (steps F z n r)) (-s) := funext fun s => by simp only [ih]
    rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun r => F (steps F z n r)), neg_zero, intervalIntegral.integral_symm]

/-- Each step changes less than the one before. -/
theorem steps_pos {F : E → E} {L : ℝ} (L0 : 0 ≤ L) (lip : ∀ y y', ‖F y - F y'‖ ≤ L * ‖y - y'‖) (cF : Continuous F) (z : E) (n : ℕ) : ∀ t, 0 ≤ t → ‖steps F z (n + 1) t - steps F z n t‖ ≤ ‖F z‖ * (L ^ n * t ^ (n + 1) / (n + 1).factorial) := by
  have up : ∀ (n : ℕ) (a t : ℝ), HasDerivAt (fun t : ℝ => a * (L ^ n * t ^ (n + 1) / (n + 1).factorial)) (a * (L ^ n * t ^ n / n.factorial)) t := fun n a t => by
    refine ((((hasDerivAt_pow (n + 1) t).const_mul (L ^ n)).div_const _).const_mul a).congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast; field_simp
  induction n with
  | zero =>
    intro t t0
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => steps F z 1 t - z) (f' := fun _ => F z) ((steps_cont cF z 1).sub continuous_const).continuousOn (fun s _ => ((steps_deriv cF z 0 s).sub_const z).hasDerivWithinAt) ?_ (up 0 ‖F z‖) (fun s _ => by simp) ⟨t0, le_rfl⟩
    simp [steps_zero]
  | succ n ih =>
    intro t t0
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => steps F z (n + 2) t - steps F z (n + 1) t) (f' := fun s => F (steps F z (n + 1) s) - F (steps F z n s)) ((steps_cont cF z _).sub (steps_cont cF z _)).continuousOn
      (fun s _ => ((steps_deriv cF z (n + 1) s).sub (steps_deriv cF z n s)).hasDerivWithinAt) ?_ (up (n + 1) ‖F z‖) (fun s hs => ?_) ⟨t0, le_rfl⟩
    · simp [steps_zero]
    · refine (lip _ _).trans ((mul_le_mul_of_nonneg_left (ih s hs.1) L0).trans (le_of_eq ?_))
      ring

theorem steps_le {F : E → E} {L : ℝ} (L0 : 0 ≤ L) (lip : ∀ y y', ‖F y - F y'‖ ≤ L * ‖y - y'‖) (cF : Continuous F) (z : E) {T : ℝ} (n : ℕ) (t : ℝ) (ht : |t| ≤ T) : ‖steps F z (n + 1) t - steps F z n t‖ ≤ ‖F z‖ * T * ((L * T) ^ n / n.factorial) := by
  have T0 := (abs_nonneg t).trans ht
  have a : ‖steps F z (n + 1) t - steps F z n t‖ ≤ ‖F z‖ * (L ^ n * |t| ^ (n + 1) / (n + 1).factorial) := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact steps_pos L0 lip cF z n t h
    · have := steps_pos (F := fun y => -F y) L0 (fun y y' => by rw [neg_sub_neg, norm_sub_rev]; exact lip y y') cF.neg z n (-t) (by linarith)
      rwa [← steps_neg, ← steps_neg, neg_neg, norm_neg, ← abs_of_nonpos h] at this
  refine a.trans ?_
  have f : (n.factorial : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_le n.le_succ
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc ‖F z‖ * (L ^ n * |t| ^ (n + 1) / (n + 1).factorial) ≤ ‖F z‖ * (L ^ n * T ^ (n + 1) / n.factorial) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- **A field that does not change too fast has a history from every start, for all times.** -/
theorem path_exists {F : E → E} {L : ℝ} (L0 : 0 ≤ L) (lip : ∀ y y', ‖F y - F y'‖ ≤ L * ‖y - y'‖) (z : E) : ∃ q : ℝ → E, q 0 = z ∧ ∀ t, HasDerivAt q (F (q t)) t := by
  have cF : Continuous F := (LipschitzWith.of_dist_le_mul (K := ⟨L, L0⟩) fun y y' => by rw [dist_eq_norm, dist_eq_norm]; exact lip y y').continuous
  have big : ∀ T : ℝ, Summable fun n : ℕ => ‖F z‖ * T * ((L * T) ^ n / n.factorial) := fun T => (Real.summable_pow_div_factorial (L * T)).mul_left _
  have sm : ∀ t, Summable fun n => steps F z (n + 1) t - steps F z n t := fun t => Summable.of_norm_bounded (big |t|) fun n => steps_le L0 lip cF z n t le_rfl
  let q : ℝ → E := fun t => z + ∑' n, (steps F z (n + 1) t - steps F z n t)
  have lim : ∀ t, Filter.Tendsto (fun n => steps F z n t) Filter.atTop (𝓝 (q t)) := fun t => by
    have := ((sm t).hasSum.tendsto_sum_nat).const_add z
    refine this.congr fun n => ?_
    rw [Finset.sum_range_sub (fun n => steps F z n t)]
    show z + (steps F z n t - z) = _
    abel
  have cq : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro t
    have : ContinuousOn q {s | |s| ≤ |t| + 1} := continuousOn_const.add (continuousOn_tsum (fun n => ((steps_cont cF z (n + 1)).sub (steps_cont cF z n)).continuousOn) (big (|t| + 1)) fun n s hs => steps_le L0 lip cF z n s hs)
    exact this.continuousAt ((continuous_abs.tendsto t).eventually (Iic_mem_nhds (by linarith)))
  have near : ∀ T t, |t| ≤ T → ∀ n, ‖steps F z n t - z‖ ≤ ∑' n : ℕ, ‖F z‖ * T * ((L * T) ^ n / n.factorial) := fun T t ht n => by
    have T0 := (abs_nonneg t).trans ht
    have e : steps F z n t - z = ∑ k ∈ Finset.range n, (steps F z (k + 1) t - steps F z k t) := by rw [Finset.sum_range_sub (fun n => steps F z n t)]; rfl
    rw [e]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => steps_le L0 lip cF z k t ht).trans ((big T).sum_le_tsum _ fun k _ => by positivity))
  have eq : ∀ t, q t = z + ∫ s in (0 : ℝ)..t, F (q s) := fun t => by
    obtain ⟨S, hS⟩ : ∃ S, S = ∑' n : ℕ, ‖F z‖ * |t| * ((L * |t|) ^ n / n.factorial) := ⟨_, rfl⟩
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := t) (l := Filter.atTop) (F := fun n s => F (steps F z n s)) (f := fun s => F (q s)) (fun _ => ‖F z‖ + L * S)
      (Filter.Eventually.of_forall fun n => (cF.comp (steps_cont cF z n)).aestronglyMeasurable) (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun s hs => ?_) intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ => (cF.tendsto _).comp (lim s))
    · exact tendsto_nhds_unique ((lim t).comp (Filter.tendsto_add_atTop_nat 1)) (h.const_add z)
    · have hs' : |s| ≤ |t| := by
        rcases le_total 0 t with h | h
        · rw [uIoc_of_le h] at hs; rw [abs_of_pos hs.1, abs_of_nonneg h]; exact hs.2
        · rw [uIoc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
      have a := lip (steps F z n s) z
      have b := near |t| s hs' n
      rw [← hS] at b
      have c := norm_add_le (F z) (F (steps F z n s) - F z)
      rw [add_sub_cancel] at c
      have := mul_le_mul_of_nonneg_left b L0
      linarith
  refine ⟨q, by rw [eq, intervalIntegral.integral_same, add_zero], fun t => ?_⟩
  have c := cF.comp cq
  exact ((intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add z).congr_of_eventuallyEq (Filter.Eventually.of_forall eq)
end path

/-! ### Part F. An example with plane waves -/

/-- A place with constant coefficients: the metric `η`, the potential `-η P²` and the levels `e a`. Hamilton's function `η p² - η P²` is zero if the momentum is `P`. -/
def plain {S : Type*} (η P : ℝ) (e : S → ℝ) : Place S := ⟨fun _ => η, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => -(η * P ^ 2), fun a _ => e a⟩

theorem plain_fine {S : Type*} (η P : ℝ) (e : S → ℝ) (I : Set ℝ) (n : ℕ) : (plain η P e).Fine I n :=
  ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ => contDiffOn_const⟩

/-- The momentum of the plane wave that belongs to a level with the energy `e`. It is near `P` for large `K`. -/
noncomputable def pace (η P e K : ℝ) : ℝ := P * √(1 - 2 * η * e / (K * P ^ 2))

/-- The plane wave. -/
noncomputable def plane (η P e K t : ℝ) : ℂ := Complex.exp (Complex.I * ((K * pace η P e K * t : ℝ) : ℂ))

theorem plane_norm (η P e K t : ℝ) : ‖plane η P e K t‖ = 1 := by rw [plane, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem small {η P e K : ℝ} (sign : η ^ 2 = 1) (P0 : P ≠ 0) (K0 : 0 < K) (le : 2 * |e| ≤ K * P ^ 2) : |2 * η * e / (K * P ^ 2)| ≤ 1 ∧ |2 * η * e / (K * P ^ 2)| = 2 * |e| / (K * P ^ 2) := by
  have pos : 0 < K * P ^ 2 := by positivity
  have h : |η| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sign, one_pow]
  have : |2 * η * e / (K * P ^ 2)| = 2 * |e| / (K * P ^ 2) := by rw [abs_div, abs_mul, abs_mul, h, abs_of_pos pos, abs_two, mul_one]
  exact ⟨by rw [this, div_le_one pos]; exact le, this⟩

/-- The plane wave solves the equation of its level. -/
theorem plane_solves {S : Type*} {η P : ℝ} {e : S → ℝ} {K : ℝ} (sign : η ^ 2 = 1) (P0 : P ≠ 0) (K0 : 0 < K) {a : S} (le : 2 * |e a| ≤ K * P ^ 2) (I : Set ℝ) :
    (plain η P e).Solves I K a (plane η P (e a) K) (fun t => Complex.I * ((K * pace η P (e a) K : ℝ) : ℂ) * plane η P (e a) K t) fun t => (Complex.I * ((K * pace η P (e a) K : ℝ) : ℂ)) ^ 2 * plane η P (e a) K t := by
  have Kc : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K0.ne'
  have d : ∀ t, HasDerivAt (plane η P (e a) K) (Complex.I * ((K * pace η P (e a) K : ℝ) : ℂ) * plane η P (e a) K t) t := fun t => by
    have := (((hasDerivAt_id t).const_mul (K * pace η P (e a) K)).ofReal_comp.const_mul Complex.I).cexp
    refine this.congr_deriv ?_
    rw [plane]
    simp only [id, mul_one]
    ring
  have c : Continuous (plane η P (e a) K) := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  refine ⟨by fun_prop, fun t _ => d t, fun t _ => ?_, fun t _ => ?_⟩
  · exact ((d t).const_mul (Complex.I * ((K * pace η P (e a) K : ℝ) : ℂ))).congr_deriv (by ring)
  · have s := (abs_le.mp (small sign P0 K0 le).1).2
    have q : pace η P (e a) K ^ 2 = P ^ 2 - 2 * η * e a / K := by
      rw [pace, mul_pow, Real.sq_sqrt (by linarith)]
      field_simp
    have q' : η * pace η P (e a) K ^ 2 = η * P ^ 2 - 2 * e a / K := by
      rw [q]
      linear_combination (-(2 * e a / K)) * sign
    have qc : (η : ℂ) * (pace η P (e a) K : ℂ) ^ 2 = η * P ^ 2 - 2 * e a * (K : ℂ)⁻¹ := by
      have := congrArg (fun r : ℝ => (r : ℂ)) q'
      push_cast at this
      rw [this, div_eq_mul_inv]
    simp only [plain]
    push_cast
    have i : (K : ℂ)⁻¹ * K = 1 := inv_mul_cancel₀ Kc
    linear_combination (-(plane η P (e a) K t)) * qc + ((K : ℂ)⁻¹ ^ 2 * η * K ^ 2 * (pace η P (e a) K : ℂ) ^ 2 * plane η P (e a) K t) * Complex.I_sq - (η * (pace η P (e a) K : ℂ) ^ 2 * plane η P (e a) K t * ((K : ℂ)⁻¹ * K + 1)) * i

/-- The momentum of the wave differs from `P` by less than a width of a fixed wave. -/
theorem pace_near {η P e K : ℝ} (sign : η ^ 2 = 1) (P0 : P ≠ 0) (K0 : 0 < K) (le : 2 * |e| ≤ K * P ^ 2) : |K * (pace η P e K - P)| ≤ 2 * |e| / |P| := by
  obtain ⟨a, b⟩ := small sign P0 K0 le
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * η * e / (K * P ^ 2) := ⟨_, rfl⟩
  rw [← hz] at a b
  have r0 := Real.sqrt_nonneg (1 - z)
  have r2 := Real.sq_sqrt (by linarith [(abs_le.mp a).2] : 0 ≤ 1 - z)
  have h : |√(1 - z) - 1| ≤ |z| := by
    have : z = -((√(1 - z) - 1) * (√(1 - z) + 1)) := by linear_combination r2
    conv_rhs => rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(1 - z) + 1)]
    nlinarith [abs_nonneg (√(1 - z) - 1)]
  have e' : K * (pace η P e K - P) = K * P * (√(1 - z) - 1) := by rw [pace, hz]; ring
  have p0 := abs_pos.mpr P0
  rw [e', abs_mul, abs_mul, abs_of_pos K0]
  calc K * |P| * |√(1 - z) - 1| ≤ K * |P| * |z| := by gcongr
    _ = 2 * |e| / |P| := by rw [b, ← sq_abs P]; field_simp

/-! ### Part G. How large the answer is -/

/-- How much of a packet of the width one is inside the cut. -/
noncomputable def inner (X : Type*) [Fintype X] (K R : ℝ) : ℝ := ∫ x : X → ℝ, cut R (far x) * Real.exp (-(K / 2 * far x))

theorem cut_nonneg (R r : ℝ) : 0 ≤ cut R r := by unfold Movingwave.cut; positivity

omit [DecidableEq X] in
theorem far_cont : Continuous (far : (X → ℝ) → ℝ) := by unfold far; fun_prop

omit [DecidableEq X] in
theorem inner_supp {R : ℝ} (R0 : 0 < R) (K : ℝ) : HasCompactSupport fun x : X → ℝ => cut R (far x) * Real.exp (-(K / 2 * far x)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : X → ℝ) R) fun x hx => by
    rw [(cut_far R0 ?_).1, zero_mul]
    by_contra h
    refine hx (mem_closedBall_zero_iff.mpr ((norm_le_far x).trans ?_))
    rw [← Real.sqrt_sq R0.le]
    exact Real.sqrt_le_sqrt (not_le.mp h).le

omit [DecidableEq X] in
theorem inner_cont (K R : ℝ) : Continuous fun x : X → ℝ => cut R (far x) * Real.exp (-(K / 2 * far x)) := by
  have := far_cont (X := X)
  have := cut_cont R
  fun_prop

omit [DecidableEq X] in
theorem inner_pos {R : ℝ} (R0 : 0 < R) (K : ℝ) : 0 < inner X K R := by
  refine (inner_cont K R).integral_pos_of_hasCompactSupport_nonneg_nonzero (inner_supp R0 K) (fun x => mul_nonneg (cut_nonneg _ _) (Real.exp_nonneg _)) (x := 0) ?_
  have : far (0 : X → ℝ) = 0 := by simp [far]
  rw [this, (cut_near R0 (by positivity)).1]
  simp

omit [DecidableEq X] in
/-- Numbers far away count as numbers near by. -/
theorem stretch (F : (X → ℝ) → ℝ) {r : ℝ} (r0 : 0 < r) : ∫ x, F x = r ^ Fintype.card X * ∫ x, F (r • x) := by
  have e := (Homeomorph.smulOfNeZero r r0.ne').isClosedEmbedding.measurableEmbedding.integral_map (μ := (volume : Measure (X → ℝ))) F
  have e' := Measure.map_addHaar_smul (volume : Measure (X → ℝ)) r0.ne'
  rw [show (⇑(Homeomorph.smulOfNeZero r r0.ne') : (X → ℝ) → X → ℝ) = (r • ·) from rfl, e', integral_smul_measure] at e
  rw [← e, Module.finrank_fintype_fun_eq_card, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

omit [DecidableEq X] in
/-- The weight of a state of the constant size `a` near a history is at most a fixed number times `inner`. -/
theorem weight_small {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {K R m a : ℝ} (K0 : 0 < K) (R0 : 0 < R) (m0 : 0 < m) {q₀ : ℝ → X → ℝ} {M : ℝ → X → X → ℂ} {c : ℝ → ℂ} {s : ℝ} (held : ∀ x : X → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M s i j).im * x j)
    {Ψ : (X → ℝ) → W} (size : ∀ q, ‖Ψ q‖ = a) (a0 : 0 ≤ a) : weight K R q₀ M c Ψ s ≤ √(2 / m + 2) ^ Fintype.card X * (‖c s‖ * a) * inner X K R := by
  obtain ⟨F, hF⟩ : ∃ F : (X → ℝ) → ℝ, F = indicator {x | far x ≤ R ^ 2} fun x => ‖c s‖ * Real.exp (-(K / 4 * hold (M s) x)) * a := ⟨_, rfl⟩
  have r0 : 0 < √(2 / m + 2) := by positivity
  have r2 : √(2 / m + 2) ^ 2 = 2 / m + 2 := Real.sq_sqrt (by positivity)
  have mr : m * (2 / m + 2) = 2 + 2 * m := by field_simp
  have meas : MeasurableSet {q : X → ℝ | far (q - q₀ s) ≤ R ^ 2} := (isClosed_le (far_cont.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have e : weight K R q₀ M c Ψ s = ∫ q, F (q - q₀ s) := by
    rw [weight, ← integral_indicator meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hF, indicator, mem_setOf_eq, size]
  have far_r : ∀ x : X → ℝ, far (√(2 / m + 2) • x) = (2 / m + 2) * far x := fun x => by
    simp only [far, Pi.smul_apply, smul_eq_mul, mul_pow, r2, Finset.mul_sum]
  rw [e, integral_sub_right_eq_self F (q₀ s), stretch F r0, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inner, ← mul_assoc, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) (((inner_cont K R).integrable_of_hasCompactSupport (inner_supp R0 K)).const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  · rw [hF]
    exact indicator_nonneg (fun _ _ => by positivity) _
  · have f0 := far_nonneg x
    rw [hF]
    by_cases h : far (√(2 / m + 2) • x) ≤ R ^ 2
    · have near : far x ≤ R ^ 2 / 2 := by
        rw [far_r] at h
        have : 0 ≤ 2 / m * far x := by positivity
        linarith
      have h1 : m * far (√(2 / m + 2) • x) ≤ hold (M s) (√(2 / m + 2) • x) := held _
      have h2 : m * far (√(2 / m + 2) • x) = (2 + 2 * m) * far x := by rw [far_r, ← mul_assoc, mr]
      have h3 : K / 2 * far x ≤ K / 4 * hold (M s) (√(2 / m + 2) • x) := by
        have : 2 * far x ≤ hold (M s) (√(2 / m + 2) • x) := by nlinarith [mul_nonneg m0.le f0]
        calc K / 2 * far x = K / 4 * (2 * far x) := by ring
          _ ≤ _ := by gcongr
      simp only [indicator, mem_setOf_eq, h, if_true]
      rw [(cut_near R0 near).1, one_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h3)) (by positivity)
    · simp only [indicator, mem_setOf_eq, h, if_false]
      exact mul_nonneg (by positivity) (mul_nonneg (cut_nonneg _ _) (Real.exp_nonneg _))

/-- **The example**: a plane wave at each place, with any amplitudes `α` for the levels. It does not depend on a lapse or on a history. -/
noncomputable def waves (η P : X → ℝ) (e : ∀ x, S x → ℝ) (K : ℝ) (α : Content S) : (X → ℝ) → Content S := state α fun x a => plane (η x) (P x) (e x a) K

/-- The example has the same size everywhere. -/
theorem waves_norm (η P : X → ℝ) (e : ∀ x, S x → ℝ) (K : ℝ) (α : Content S) (q : X → ℝ) : ‖waves η P e K α q‖ = ‖α‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [waves, state_at, norm_mul, norm_prod, Finset.prod_congr rfl fun x _ => plane_norm (η x) (P x) (e x (b x)) K (q x), Finset.prod_const_one, mul_one]

theorem waves_cont (η P : X → ℝ) (e : ∀ x, S x → ℝ) (K : ℝ) (α : Content S) : Continuous (waves η P e K α) := by
  unfold waves state plane
  fun_prop

/-- The width one at the start. -/
def one (i j : X) : ℂ := if i = j then Complex.I else 0

theorem one_bend (x : X → ℝ) (i : X) : bend (fun i j => (starRingEnd ℂ) (one i j)) x i = -(Complex.I * x i) := by
  have : ∀ j, (starRingEnd ℂ) (one i j) * x j = if i = j then -(Complex.I * x i) else 0 := fun j => by
    by_cases h : i = j
    · subst h; simp [one]
    · simp [one, h]
  rw [bend, Finset.sum_congr rfl fun j _ => this j]
  simp

theorem one_wide (x : X → ℝ) (x0 : x ≠ 0) : 0 < ∑ i, ∑ j, x i * (one i j).im * x j := by
  have : ∀ i, ∑ j, x i * (one i j).im * x j = x i ^ 2 := fun i => by
    have : ∀ j, x i * (one i j).im * x j = if i = j then x i ^ 2 else 0 := fun j => by
      by_cases h : i = j
      · subst h; simp [one]; ring
      · simp [one, h]
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x0
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by have : x i ≠ 0 := hi; positivity⟩

/-- The packet at the start of the history. -/
theorem start_wave (K R : ℝ) (P x : X → ℝ) : wave K R 1 0 P (fun i j => (starRingEnd ℂ) (one i j)) x = Complex.exp (-(Complex.I * ((K * ∑ i, P i * x i : ℝ) : ℂ))) * ((cut R (far x) * Real.exp (-(K / 2 * far x)) : ℝ) : ℂ) := by
  have h : ∑ i, (x i : ℂ) * bend (fun i j => (starRingEnd ℂ) (one i j)) x i = -(Complex.I * ((far x : ℝ) : ℂ)) := by
    simp only [one_bend, far]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have g : -(Complex.I * K * phase 0 P (fun i j => (starRingEnd ℂ) (one i j)) x) = -(Complex.I * ((K * ∑ i, P i * x i : ℝ) : ℂ)) + ((-(K / 2 * far x) : ℝ) : ℂ) := by
    rw [phase, h]
    push_cast
    linear_combination (K / 2 * (far x : ℂ)) * Complex.I_sq
  rw [wave, g, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast
  ring

/-- The phase between the wave of a level and the packet. -/
noncomputable def off (η P : X → ℝ) (e : ∀ x, S x → ℝ) (K : ℝ) (b : ∀ x, S x) (x : X → ℝ) : ℝ := ∑ i, K * (pace (η i) (P i) (e i (b i)) K - P i) * x i

/-- What stands under the integral of the answer, in one part of the content. -/
theorem under (η P : X → ℝ) (e : ∀ x, S x → ℝ) (K R : ℝ) (α : Content S) (z x : X → ℝ) (b : ∀ x, S x) :
    wave K R 1 0 P (fun i j => (starRingEnd ℂ) (one i j)) x * waves η P e K α (x + z) b
      = α b * Complex.exp (((∑ i, K * pace (η i) (P i) (e i (b i)) K * z i : ℝ) : ℂ) * Complex.I) * (((cut R (far x) * Real.exp (-(K / 2 * far x)) : ℝ) : ℂ) * Complex.exp (((off η P e K b x : ℝ) : ℂ) * Complex.I)) := by
  have h : ∏ i, plane (η i) (P i) (e i (b i)) K ((x + z) i) = Complex.exp (((∑ i, K * pace (η i) (P i) (e i (b i)) K * (x i + z i) : ℝ) : ℂ) * Complex.I) := by
    simp only [plane, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; push_cast; ring
  have g : -(Complex.I * ((K * ∑ i, P i * x i : ℝ) : ℂ)) + ((∑ i, K * pace (η i) (P i) (e i (b i)) K * (x i + z i) : ℝ) : ℂ) * Complex.I
      = ((∑ i, K * pace (η i) (P i) (e i (b i)) K * z i : ℝ) : ℂ) * Complex.I + ((off η P e K b x : ℝ) : ℂ) * Complex.I := by
    have : ∑ i, K * pace (η i) (P i) (e i (b i)) K * (x i + z i) = ∑ i, K * pace (η i) (P i) (e i (b i)) K * z i + off η P e K b x + K * ∑ i, P i * x i := by
      rw [off, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    push_cast
    ring
  rw [start_wave, waves, state_at, h]
  have k := congrArg Complex.exp g
  rw [Complex.exp_add, Complex.exp_add] at k
  linear_combination (α b * ((cut R (far x) * Real.exp (-(K / 2 * far x)) : ℝ) : ℂ)) * k

omit [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [DecidableEq X] in
/-- Inside the cut this phase is at most one, if the cut is small enough. -/
theorem off_le {η P : X → ℝ} {e : ∀ x, S x → ℝ} {K R : ℝ} (sign : ∀ x, η x ^ 2 = 1) (P0 : ∀ x, P x ≠ 0) (K0 : 0 < K) (R0 : 0 < R) (le : ∀ x a, 2 * |e x a| ≤ K * P x ^ 2) {b : ∀ x, S x} (narrow : R * ∑ x, 2 * |e x (b x)| / |P x| ≤ 1)
    {x : X → ℝ} (near : far x ≤ R ^ 2) : |off η P e K b x| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ narrow)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a : |x i| ≤ R := (one_le x i).trans ((Real.sqrt_le_sqrt near).trans (Real.sqrt_sq R0.le).le)
  rw [abs_mul, mul_comm R]
  exact mul_le_mul (pace_near (sign i) (P0 i) K0 (le i (b i))) a (abs_nonneg _) (by positivity)

omit [DecidableEq X] in
/-- The integral with this phase is at least half the integral without it. -/
theorem half {K R : ℝ} (R0 : 0 < R) {f : (X → ℝ) → ℝ} (cf : Continuous f) (small : ∀ x, far x ≤ R ^ 2 → |f x| ≤ 1) :
    1 / 2 * inner X K R ≤ ‖∫ x : X → ℝ, ((cut R (far x) * Real.exp (-(K / 2 * far x)) : ℝ) : ℂ) * Complex.exp ((f x : ℂ) * Complex.I)‖ := by
  have ci := inner_cont (X := X) K R
  have sup := inner_supp (X := X) R0 K
  have ig : Integrable fun x : X → ℝ => ((cut R (far x) * Real.exp (-(K / 2 * far x)) : ℝ) : ℂ) * Complex.exp ((f x : ℂ) * Complex.I) := by
    refine Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp ci).mul (by fun_prop)) ?_
    exact (sup.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
  refine le_trans ?_ (Complex.re_le_norm _)
  have re : (∫ x : X → ℝ, ((cut R (far x) * Real.exp (-(K / 2 * far x)) : ℝ) : ℂ) * Complex.exp ((f x : ℂ) * Complex.I)).re = ∫ x : X → ℝ, cut R (far x) * Real.exp (-(K / 2 * far x)) * Real.cos (f x) := by
    have := Complex.reCLM.integral_comp_comm ig
    simp only [Complex.reCLM_apply] at this
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
  rw [re, inner, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (by norm_num) (mul_nonneg (cut_nonneg _ _) (Real.exp_nonneg _))) ((ci.mul (Real.continuous_cos.comp cf)).integrable_of_hasCompactSupport sup.mul_right) (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : far x ≤ R ^ 2
  · have c : 1 / 2 ≤ Real.cos (f x) := by
      have := Real.one_sub_sq_div_two_le_cos (x := f x)
      have := (sq_le_one_iff_abs_le_one _).mpr (small x h)
      linarith
    have := mul_le_mul_of_nonneg_left c (mul_nonneg (cut_nonneg R (far x)) (Real.exp_nonneg (-(K / 2 * far x))))
    simp only
    linarith
  · simp [(cut_far R0 (not_le.mp h).le).1]

/-- **The answer is not small.** At the start of the history the answer of the example is at least half of what a wave of the same size can give. -/
theorem told_big {η P : X → ℝ} {e : ∀ x, S x → ℝ} {K R : ℝ} (sign : ∀ x, η x ^ 2 = 1) (P0 : ∀ x, P x ≠ 0) (K0 : 0 < K) (R0 : 0 < R) (le : ∀ x a, 2 * |e x a| ≤ K * P x ^ 2) (narrow : ∀ b : ∀ x, S x, R * ∑ x, 2 * |e x (b x)| / |P x| ≤ 1)
    {q₀ : ℝ → X → ℝ} {M : ℝ → X → X → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (M0 : M 0 = one) (c0 : c 0 = 1) (A0 : A 0 = 0) (α : Content S) :
    1 / 2 * inner X K R * ‖α‖ ≤ ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖ := by
  obtain ⟨G, hG⟩ : ∃ G : (X → ℝ) → Content S, G = fun x => wave K R 1 0 P (fun i j => (starRingEnd ℂ) (one i j)) x • waves η P e K α (x + q₀ 0) := ⟨_, rfl⟩
  have t : told K R q₀ (fun _ => P) M c A (waves η P e K α) 0 = ∫ x, G x := by
    rw [told, ← integral_sub_right_eq_self G (q₀ 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hG, mirror, M0, c0, A0, map_one, sub_add_cancel]
  have cG : Continuous G := by
    rw [hG]
    refine Continuous.smul ?_ ((waves_cont η P e K α).comp (continuous_id.add continuous_const))
    rw [show wave K R 1 0 P (fun i j => (starRingEnd ℂ) (one i j)) = _ from funext (start_wave K R P)]
    exact (by fun_prop : Continuous fun x : X → ℝ => Complex.exp (-(Complex.I * ((K * ∑ i, P i * x i : ℝ) : ℂ)))).mul (Complex.continuous_ofReal.comp (inner_cont K R))
  have sG : HasCompactSupport G := by
    refine (inner_supp (X := X) R0 K).mono' fun x hx => subset_closure ?_
    contrapose! hx
    have h0 : cut R (far x) * Real.exp (-(K / 2 * far x)) = 0 := notMem_support.mp hx
    simp only [hG, start_wave, notMem_support, h0, Complex.ofReal_zero, mul_zero, zero_smul]
  have part : ∀ b, 1 / 2 * inner X K R * ‖α b‖ ≤ ‖(∫ x, G x) b‖ := fun b => by
    have h := (EuclideanSpace.proj b : Content S →L[ℂ] ℂ).integral_comp_comm (μ := volume) (cG.integrable_of_hasCompactSupport sG)
    have h' : (∫ x, G x) b = ∫ x, G x b := h.symm
    have f : ∀ x, G x b = wave K R 1 0 P (fun i j => (starRingEnd ℂ) (one i j)) x * waves η P e K α (x + q₀ 0) b := fun x => by
      rw [hG]
      rfl
    simp only [h', f, under]
    rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (half R0 (by unfold off; fun_prop) fun x hx => off_le sign P0 K0 R0 le (narrow b) hx) (norm_nonneg _)
  have i0 := (inner_pos (X := X) R0 K).le
  rw [t, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / 2 * inner X K R * ‖α‖), EuclideanSpace.norm_eq (∫ x, G x), mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun b _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (part b) 2

/-- The equation of the place `x` in the example. -/
noncomputable def flat (η P : X → ℝ) (e : ∀ x, S x → ℝ) (x : X) : Law X (Content S) := law (fun x => plain (η x) (P x) (e x)) x

/-- **The example obeys the equation without time of every place.** -/
theorem waves_obey {η P : X → ℝ} {e : ∀ x, S x → ℝ} {K : ℝ} (sign : ∀ x, η x ^ 2 = 1) (P0 : ∀ x, P x ≠ 0) (K0 : 0 < K) (le : ∀ x a, 2 * |e x a| ≤ K * P x ^ 2) (α : Content S) {k : Set (X → ℝ)} (kc : IsCompact k) (x : X) :
    Obeys (flat η P e x) K k (waves η P e K α) :=
  product_obeys (C := fun x => plain (η x) (P x) (e x)) (I := fun _ => univ) (fun _ => isOpen_univ) (n := 0) (fun _ => plain_fine _ _ _ _ _) (fun x _ => plane_solves (sign x) (P0 x) K0 (le x _) univ) α kc (fun _ _ _ => trivial) x

/-- Hamilton's function of every place is zero at the momentum `P`. -/
theorem flat_ham (η P : X → ℝ) (e : ∀ x, S x → ℝ) (x : X) (q : X → ℝ) : ham (flat η P e x) P q = 0 := by
  simp only [ham, flat, law, weak, plain, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_self, mul_zero, add_zero]
  ring

/-- **The histories of the example.** The momentum stays `P`, and the variable of the place `x` goes ahead with the speed `N x * η x * P x`. These are Hamilton's equations for the lapses `N`. -/
theorem flat_motion {η P : X → ℝ} {e : ∀ x, S x → ℝ} {N : X → (X → ℝ) → ℝ} {T : ℝ} {q₀ : ℝ → X → ℝ} (goes : ∀ s ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => q₀ s x) (N x (q₀ s) * (η x * P x)) s) :
    Motion (total fun x => times (flat η P e x) (N x)) T q₀ fun _ => P where
  goes s hs i := by
    refine (goes s hs i).congr_deriv ?_
    have : ∀ x j, (times (flat η P e x) (N x)).metric (q₀ s) i j = if i = x then if j = x then N x (q₀ s) * η x else 0 else 0 := fun x j => by
      simp only [times, flat, law, weak, plain, mul_ite, mul_zero]
    have z : ∀ x, (times (flat η P e x) (N x)).shift (q₀ s) i = 0 := fun x => by simp only [times, flat, law, weak, plain, ite_self, mul_zero]
    simp only [speed, total, this, z, Finset.sum_const_zero, add_zero]
    have : ∀ j, ∑ x, (if i = x then if j = x then N x (q₀ s) * η x else 0 else 0) = if j = i then N i (q₀ s) * η i else 0 := fun j => by simp
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  pushed s hs i := by
    have : ham (total fun x => times (flat η P e x) (N x)) P = fun _ => 0 := funext fun q => by
      rw [ham_total]
      exact Finset.sum_eq_zero fun x _ => by rw [flat_ham, mul_zero]
    rw [this, hill]
    simpa using hasDerivAt_const s (P i)

omit [DecidableEq X] in
/-- **Lapses that do not change too fast have a history from every start, for all times.** -/
theorem flat_exists (η P : X → ℝ) {N : X → (X → ℝ) → ℝ} {L : ℝ} (L0 : 0 ≤ L) (lip : ∀ x q q', |N x q - N x q'| ≤ L * ‖q - q'‖) (z : X → ℝ) :
    ∃ q₀ : ℝ → X → ℝ, q₀ 0 = z ∧ ∀ s x, HasDerivAt (fun s => q₀ s x) (N x (q₀ s) * (η x * P x)) s := by
  obtain ⟨q, q0, dq⟩ := path_exists (F := fun q x => N x q * (η x * P x)) (L := L * ∑ x, |η x * P x|) (mul_nonneg L0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (fun q q' => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg L0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (norm_nonneg _))).mpr fun x => ?_
    have one := Finset.single_le_sum (f := fun x => |η x * P x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    rw [Pi.sub_apply, ← sub_mul, Real.norm_eq_abs, abs_mul]
    calc _ ≤ L * ‖q - q'‖ * ∑ x, |η x * P x| := mul_le_mul (lip x q q') one (abs_nonneg _) (by positivity)
      _ = _ := by ring) z
  exact ⟨q, q0, fun s x => (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (dq s)⟩

/-- The neighbours and the weight of the example are at most a fixed number times its answer at the start. -/
theorem waves_bounds {η P : X → ℝ} {e : ∀ x, S x → ℝ} {R T : ℝ} (sign : ∀ x, η x ^ 2 = 1) (P0 : ∀ x, P x ≠ 0) (R0 : 0 < R) (narrow : ∀ b : ∀ x, S x, R * ∑ x, 2 * |e x (b x)| / |P x| ≤ 1)
    {q₀ : ℝ → X → ℝ} {M : ℝ → X → X → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (M0 : M 0 = one) (c0 : c 0 = 1) (A0 : A 0 = 0) (held : Held T M) (cc : ContinuousOn c (Icc 0 T)) :
    ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → (∀ x a, 2 * |e x a| ≤ K * P x ^ 2) → ∀ α : Content S, ∀ s ∈ Icc 0 T,
      weight K R q₀ M c (waves η P e K α) s ≤ D * ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖
      ∧ ∀ l : List X, l.length ≤ 2 → ‖beside K R q₀ (fun _ => P) M c A (waves η P e K α) s l‖ ≤ D * ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖ := by
  obtain ⟨C₀, C₀0, h₀⟩ := beside_le (W := Content S) 0 R0 (q₀ := q₀) (p := fun _ => P) (c := c) (A := A) held
  obtain ⟨C₁, C₁0, h₁⟩ := beside_le (W := Content S) 1 R0 (q₀ := q₀) (p := fun _ => P) (c := c) (A := A) held
  obtain ⟨C₂, C₂0, h₂⟩ := beside_le (W := Content S) 2 R0 (q₀ := q₀) (p := fun _ => P) (c := c) (A := A) held
  obtain ⟨m, m0, held⟩ := held
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cc
  obtain ⟨E, hE⟩ : ∃ E, E = √(2 / m + 2) ^ Fintype.card X * (|b| * 2) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨(1 + C₀ + C₁ + C₂) * E, by positivity, fun K K1 le α s hs => ?_⟩
  have K0 : 0 < K := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖ := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  have big : 1 / 2 * inner X K R * ‖α‖ ≤ r := by rw [hr]; exact told_big sign P0 K0 R0 le narrow M0 c0 A0 α
  have w : weight K R q₀ M c (waves η P e K α) s ≤ E * r := by
    refine (weight_small K0 R0 m0 (held s hs) (waves_norm η P e K α) (norm_nonneg _)).trans ?_
    have i0 := (inner_pos (X := X) R0 K).le
    have cb : ‖c s‖ ≤ |b| := (hb s hs).trans (le_abs_self b)
    calc √(2 / m + 2) ^ Fintype.card X * (‖c s‖ * ‖α‖) * inner X K R ≤ √(2 / m + 2) ^ Fintype.card X * (|b| * ‖α‖) * inner X K R := by gcongr
      _ = E * (1 / 2 * inner X K R * ‖α‖) := by rw [hE]; ring
      _ ≤ E * r := by gcongr
  have cΨ := waves_cont η P e K α
  have Er : 0 ≤ E * r := by positivity
  rw [← hr]
  have up : ∀ C, 0 ≤ C → C ≤ 1 + C₀ + C₁ + C₂ → C * weight K R q₀ M c (waves η P e K α) s ≤ (1 + C₀ + C₁ + C₂) * E * r := fun C C0 hC => by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left w C0).trans (mul_le_mul_of_nonneg_right hC Er)
  refine ⟨by simpa using up 1 zero_le_one (by linarith), fun l hl => ?_⟩
  have cases : l.length = 0 ∨ l.length = 1 ∨ l.length = 2 := by omega
  rcases cases with h | h | h
  · exact (h₀ K K1 _ cΨ s hs l h).trans (up _ C₀0 (by linarith))
  · exact (h₁ K K1 _ cΨ s hs l h).trans (up _ C₁0 (by linarith))
  · exact (h₂ K K1 _ cΨ s hs l h).trans (up _ C₂0 (by linarith))

/-- The age of the content in the example: the energy at each place times the integral of the lapse at this place. -/
noncomputable def ages (e : ∀ x, S x → ℝ) (N : X → (X → ℝ) → ℝ) (q₀ : ℝ → X → ℝ) (t : ℝ) (b : ∀ x, S x) : ℝ := ∑ x, e x (b x) * ∫ s in (0 : ℝ)..t, N x (q₀ s)

omit [DecidableEq X] [∀ x, DecidableEq (S x)] in
/-- Each place has its own factor: the piece of content at the place `x` is older by the integral of the lapse at this place, and the lapses at other places do not count for it. -/
theorem older_ages (e : ∀ x, S x → ℝ) (N : X → (X → ℝ) → ℝ) (q₀ : ℝ → X → ℝ) (t : ℝ) (v : Content S) (b : ∀ x, S x) :
    older (ages e N q₀ t) v b = (∏ x, Complex.exp (-(Complex.I * ((e x (b x) * ∫ s in (0 : ℝ)..t, N x (q₀ s) : ℝ) : ℂ)))) * v b := by
  show Complex.exp (-(Complex.I * ((ages e N q₀ t b : ℝ) : ℂ))) * v b = _
  rw [← Complex.exp_sum, ages, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_neg_distrib]

omit [DecidableEq X] [∀ x, DecidableEq (S x)] in
/-- There is a radius that is small enough for the energies. -/
theorem narrow_exists (P : X → ℝ) (e : ∀ x, S x → ℝ) : ∃ R : ℝ, 0 < R ∧ ∀ b : ∀ x, S x, R * ∑ x, 2 * |e x (b x)| / |P x| ≤ 1 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ x, ∑ a, 2 * |e x a| / |P x| := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ => by positivity
  refine ⟨1 / (1 + Z), by positivity, fun b => ?_⟩
  have : ∑ x, 2 * |e x (b x)| / |P x| ≤ Z := by
    rw [hZ]
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun a => 2 * |e x a| / |P x|) (fun _ _ => by positivity) (Finset.mem_univ (b x))
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **An example in which every place has its own time.** There is a place for each `x` in the finite set `X`. The metric at the place `x` is `η x = 1` or `-1`, the potential is `-η x P x ^ 2`, and the piece of content there has the energies `e x a`. The lapses `N x` are any smooth functions of all the heavy variables, and `q₀` is a history for them. The state is a plane wave at each place, with any amplitudes `α`. It does not depend on the lapses.

Then Hamilton's function is zero at every place, and there is a packet along the history with a number `D` such that for every `K ≥ 1` that is not too small for the energies and for all amplitudes `α`:
the state obeys the equation of every place;
the answer at the start is not zero if `α` is not zero;
at each moment `t` the answer is the one at the start, in which the piece of content at each place `x` has got older by the integral of the lapse `N x`, with an error of at most `D / √K` times the answer at the start. -/
theorem places_example {η P : X → ℝ} (sign : ∀ x, η x ^ 2 = 1) (P0 : ∀ x, P x ≠ 0) (e : ∀ x, S x → ℝ) {N : X → (X → ℝ) → ℝ} (sN : ∀ x, ContDiff ℝ 3 (N x)) {T : ℝ} (T0 : 0 ≤ T) {q₀ : ℝ → X → ℝ}
    (goes : ∀ s ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => q₀ s x) (N x (q₀ s) * (η x * P x)) s) {R : ℝ} (R0 : 0 < R) (narrow : ∀ b : ∀ x, S x, R * ∑ x, 2 * |e x (b x)| / |P x| ≤ 1) :
    Motion (total fun x => times (flat η P e x) (N x)) T q₀ (fun _ => P) ∧ (∀ x s, ham (flat η P e x) P (q₀ s) = 0) ∧
    ∃ M c A, M 0 = one ∧ c 0 = 1 ∧ A 0 = 0 ∧ Goes (total fun x => times (flat η P e x) (N x)) T q₀ (fun _ => P) M c A ∧
      ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → (∀ x a, 2 * |e x a| ≤ K * P x ^ 2) → ∀ α : Content S,
        (Continuous (waves η P e K α) ∧ ∀ k, IsCompact k → ∀ x, Obeys (flat η P e x) K k (waves η P e K α))
        ∧ (α ≠ 0 → told K R q₀ (fun _ => P) M c A (waves η P e K α) 0 ≠ 0)
        ∧ ∀ t ∈ Icc 0 T, ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) t - older (ages e N q₀ t) (told K R q₀ (fun _ => P) M c A (waves η P e K α) 0)‖
            ≤ D / √K * ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖ := by
  have y : Motion (total fun x => times (flat η P e x) (N x)) T q₀ (fun _ => P) := flat_motion goes
  have all : ∀ q : X → ℝ, q ∈ box fun _ : X => univ := fun _ _ => trivial
  obtain ⟨M, c, A, M0, c0, A0, g, -, h⟩ := places_contain (C := fun x => plain (η x) (P x) (e x)) (I := fun _ => univ) (fun _ => isOpen_univ) (n := 0) (fun _ => plain_fine _ _ _ _ _) (fun x => (sN x).contDiffOn) T0 y (fun s _ => all _) (M₀ := one)
    (fun i j => by simp only [one, eq_comm]) one_wide
  obtain ⟨D₁, D₁0, h⟩ := h R R0 fun q _ => all q
  have cc : ContinuousOn c (Icc 0 T) := fun s hs => (g.number s hs).continuousAt.continuousWithinAt
  obtain ⟨D₂, D₂0, h₂⟩ := waves_bounds (e := e) (q₀ := q₀) sign P0 R0 narrow M0 c0 A0 g.held cc
  refine ⟨y, fun x s => flat_ham η P e x _, M, c, A, M0, c0, A0, g, 2 * D₁ * D₂, by positivity, fun K K1 le α => ⟨⟨waves_cont η P e K α, fun k kc x => waves_obey sign P0 (by linarith) le α kc x⟩, fun α0 z => ?_, fun t ht => ?_⟩⟩
  · have := told_big (q₀ := q₀) sign P0 (by linarith : 0 < K) R0 le narrow M0 c0 A0 α
    rw [z, norm_zero] at this
    have i := inner_pos (X := X) R0 K
    have := norm_pos_iff.mpr α0
    have : 0 < 1 / 2 * inner X K R * ‖α‖ := by positivity
    linarith
  · obtain ⟨r, hr⟩ : ∃ r, r = ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖ := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
    have b := h₂ K K1 le α
    have key := h K K1 _ _ _ (fun x a => plane_solves (sign x) (P0 x) (by linarith) (le x a) univ) α (D₂ * r) (by positivity) (fun s hs l hl => by rw [hr]; exact (b s hs).2 l hl) (D₂ * r) (fun s hs => by rw [hr]; exact (b s hs).1) t ht
    have same : age (fun x => plain (η x) (P x) (e x)) N q₀ t = ages e N q₀ t := funext fun b => Finset.sum_congr rfl fun x _ => by
      simp only [plain]
      rw [intervalIntegral.integral_mul_const, mul_comm]
    rw [same] at key
    rw [← hr]
    refine key.trans (le_of_eq ?_)
    ring

/-- **All lapses at once.** In the example let the lapses be smooth and not change too fast (`lip`). Then there is a history from every start `z`, for every length `T`, and the conclusion of `places_example` holds along it. So the one family of states `waves` contains, for every such choice of the lapses, a time of its own for each place. -/
theorem places_lapses {η P : X → ℝ} (sign : ∀ x, η x ^ 2 = 1) (P0 : ∀ x, P x ≠ 0) (e : ∀ x, S x → ℝ) {N : X → (X → ℝ) → ℝ} (sN : ∀ x, ContDiff ℝ 3 (N x)) {L : ℝ} (L0 : 0 ≤ L) (lip : ∀ x q q', |N x q - N x q'| ≤ L * ‖q - q'‖)
    {T : ℝ} (T0 : 0 ≤ T) (z : X → ℝ) {R : ℝ} (R0 : 0 < R) (narrow : ∀ b : ∀ x, S x, R * ∑ x, 2 * |e x (b x)| / |P x| ≤ 1) :
    ∃ q₀ : ℝ → X → ℝ, q₀ 0 = z ∧ Motion (total fun x => times (flat η P e x) (N x)) T q₀ (fun _ => P) ∧ ∃ M c A D, 0 ≤ D ∧ ∀ K, 1 ≤ K → (∀ x a, 2 * |e x a| ≤ K * P x ^ 2) → ∀ α : Content S,
      (∀ k, IsCompact k → ∀ x, Obeys (flat η P e x) K k (waves η P e K α)) ∧ (α ≠ 0 → told K R q₀ (fun _ => P) M c A (waves η P e K α) 0 ≠ 0)
      ∧ ∀ t ∈ Icc 0 T, ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) t - older (ages e N q₀ t) (told K R q₀ (fun _ => P) M c A (waves η P e K α) 0)‖ ≤ D / √K * ‖told K R q₀ (fun _ => P) M c A (waves η P e K α) 0‖ := by
  obtain ⟨q₀, start, goes⟩ := flat_exists η P L0 lip z
  obtain ⟨y, -, M, c, A, -, -, -, -, D, D0, h⟩ := places_example sign P0 e sN T0 (fun s _ => goes s) R0 narrow
  exact ⟨q₀, start, y, M, c, A, D, D0, fun K K1 le α => ⟨(h K K1 le α).1.2, (h K K1 le α).2⟩⟩

/-- The levels `0` and `1 / 2` at each of two places. -/
noncomputable def pair (_ : Fin 2) (a : Fin 2) : ℝ := (a : ℝ) / 2

/-- **Two places with numbers.** Each place has the metric `-1`, as the size of space has in relativity, the momentum `1`, and the levels `0` and `1 / 2`. The lapses are any two constants `n 0` and `n 1`. All the conditions of `places_example` hold for every `K ≥ 1`. In the part with the levels `b 0` and `b 1` the answer gets the phase `t (n 0 * energy + n 1 * energy)`: the first piece of content gets older by `n 0 * t`, and the second by `n 1 * t`. -/
theorem two_places (n : Fin 2 → ℝ) {T : ℝ} (T0 : 0 ≤ T) (z : Fin 2 → ℝ) :
    ∃ (R : ℝ) (q₀ : ℝ → Fin 2 → ℝ) (M : ℝ → Fin 2 → Fin 2 → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (D : ℝ), 0 < R ∧ q₀ 0 = z ∧ 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ α : Content fun _ : Fin 2 => Fin 2,
      (∀ k, IsCompact k → ∀ x, Obeys (flat (fun _ => -1) (fun _ => 1) pair x) K k (waves (fun _ => -1) (fun _ => 1) pair K α))
      ∧ (α ≠ 0 → told K R q₀ (fun _ _ => 1) M c A (waves (fun _ => -1) (fun _ => 1) pair K α) 0 ≠ 0)
      ∧ ∀ t ∈ Icc 0 T, ‖told K R q₀ (fun _ _ => 1) M c A (waves (fun _ => -1) (fun _ => 1) pair K α) t
          - older (fun b => t * (n 0 * pair 0 (b 0) + n 1 * pair 1 (b 1))) (told K R q₀ (fun _ _ => 1) M c A (waves (fun _ => -1) (fun _ => 1) pair K α) 0)‖
            ≤ D / √K * ‖told K R q₀ (fun _ _ => 1) M c A (waves (fun _ => -1) (fun _ => 1) pair K α) 0‖ := by
  obtain ⟨R, R0, narrow⟩ := narrow_exists (fun _ : Fin 2 => (1 : ℝ)) pair
  obtain ⟨q₀, start, -, M, c, A, D, D0, h⟩ := places_lapses (η := fun _ : Fin 2 => -1) (P := fun _ => 1) (fun _ => by norm_num) (fun _ => one_ne_zero) pair (N := fun x _ => n x) (fun _ => contDiff_const) le_rfl (by simp) T0 z R0 narrow
  refine ⟨R, q₀, M, c, A, D, R0, start, D0, fun K K1 α => ?_⟩
  obtain ⟨a, b, d⟩ := h K K1 (fun x a => by fin_cases a <;> norm_num [pair] <;> linarith) α
  refine ⟨a, b, fun t ht => ?_⟩
  have same : ages pair (fun x _ => n x) q₀ t = fun b : Fin 2 → Fin 2 => t * (n 0 * pair 0 (b 0) + n 1 * pair 1 (b 1)) := funext fun b => by
    simp only [ages, intervalIntegral.integral_const, Fin.sum_univ_two, smul_eq_mul, sub_zero]
    ring
  rw [← same]
  exact d t ht

#print axioms levels_at
#print axioms levels_self
#print axioms box_open
#print axioms fine
#print axioms product_split
#print axioms product_update
#print axioms product_slope
#print axioms product_cont
#print axioms sums_at
#print axioms state_at
#print axioms sums_slope
#print axioms sums_cont
#print axioms product_state
#print axioms product_obeys
#print axioms one_line
#print axioms one_part
#print axioms exists_states
#print axioms exists_part
#print axioms older_norm
#print axioms older_sum
#print axioms older_moves
#print axioms adds
#print axioms levels_sum
#print axioms energy_sum
#print axioms age_moves
#print axioms places_contain
#print axioms steps_cont
#print axioms steps_deriv
#print axioms steps_zero
#print axioms steps_neg
#print axioms steps_pos
#print axioms steps_le
#print axioms path_exists
#print axioms plain_fine
#print axioms plane_norm
#print axioms small
#print axioms plane_solves
#print axioms pace_near
#print axioms cut_nonneg
#print axioms far_cont
#print axioms inner_supp
#print axioms inner_cont
#print axioms inner_pos
#print axioms stretch
#print axioms weight_small
#print axioms waves_norm
#print axioms waves_cont
#print axioms one_bend
#print axioms one_wide
#print axioms start_wave
#print axioms under
#print axioms off_le
#print axioms half
#print axioms told_big
#print axioms waves_obey
#print axioms flat_ham
#print axioms flat_motion
#print axioms flat_exists
#print axioms waves_bounds
#print axioms older_ages
#print axioms narrow_exists
#print axioms places_example
#print axioms places_lapses
#print axioms two_places
end Placestates
