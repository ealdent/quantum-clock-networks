import Eachplace
import Bianchi

/- Places that do not act on each other. Each has its own space of states, and the space of states of the universe is their product. At each place the energy has to be zero. In general relativity this is what is left where the slopes from place to place no longer matter, as is expected close to a beginning or an end of time, or when gravity is very strong. -/
namespace Separated
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory Eachplace
open scoped InnerProductSpace Topology ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **The product of the places.** `τ f` is the state of the universe in which the place `x` is in the state `f x`. The sums of such states come close to every state. -/
structure Product (τ : (X → K) → J) : Prop where
  inner : ∀ f g, ⟪τ f, τ g⟫_ℂ = ∏ x, ⟪f x, g x⟫_ℂ
  all : Dense (Submodule.span ℂ (Set.range τ) : Set J)

variable {τ : (X → K) → J}

omit [DecidableEq X] in
theorem Product.norm (t : Product τ) (f : X → K) : ‖τ f‖ = ∏ x, ‖f x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp ?_
  have := t.inner f f
  simp only [inner_self_eq_norm_sq_to_K] at this
  rw [← Finset.prod_pow]
  exact_mod_cast this

omit [DecidableEq X] in
theorem Product.cont (t : Product τ) : Continuous τ := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ g, ‖τ g - τ f‖ = √(‖∏ x, ⟪g x, g x⟫_ℂ - ∏ x, ⟪g x, f x⟫_ℂ - ∏ x, ⟪f x, g x⟫_ℂ + ∏ x, ⟪f x, f x⟫_ℂ‖) := fun g => by
    rw [← t.inner, ← t.inner, ← t.inner, ← t.inner, show ⟪τ g, τ g⟫_ℂ - ⟪τ g, τ f⟫_ℂ - ⟪τ f, τ g⟫_ℂ + ⟪τ f, τ f⟫_ℂ = ⟪τ g - τ f, τ g - τ f⟫_ℂ by simp only [inner_sub_left, inner_sub_right]; ring, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, Real.sqrt_sq (norm_nonneg _)]
  have c : Continuous fun g : X → K => √(‖∏ x, ⟪g x, g x⟫_ℂ - ∏ x, ⟪g x, f x⟫_ℂ - ∏ x, ⟪f x, g x⟫_ℂ + ∏ x, ⟪f x, f x⟫_ℂ‖) := by fun_prop
  have := c.tendsto f
  simp only [← e] at this
  simpa using this

omit [DecidableEq X] in
/-- What holds for the states `τ f`, for sums and for limits, holds for all states. -/
theorem Product.every (t : Product τ) {A B : J →L[ℂ] J} (h : ∀ f, A (τ f) = B (τ f)) (y : J) : A y = B y := by
  refine closure_minimal (t := {y | A y = B y}) (fun y hy => ?_) (isClosed_eq A.continuous B.continuous) (t.all y)
  refine Submodule.span_induction (p := fun y _ => A y = B y) ?_ (by simp) (fun a b _ _ ha hb => by show A (a + b) = B (a + b); rw [map_add, map_add, ha, hb]) (fun c a _ ha => by show A (c • a) = B (c • a); rw [map_smul, map_smul, ha]) hy
  rintro _ ⟨f, rfl⟩; exact h f

omit [DecidableEq X] in
theorem Product.same (t : Product τ) {y z : J} (h : ∀ f, ⟪τ f, y⟫_ℂ = ⟪τ f, z⟫_ℂ) : y = z := by
  refine ext_inner_left ℂ fun w => ?_
  refine closure_minimal (t := {w | ⟪w, y⟫_ℂ = ⟪w, z⟫_ℂ}) (fun w hw => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) (t.all w)
  refine Submodule.span_induction (p := fun w _ => ⟪w, y⟫_ℂ = ⟪w, z⟫_ℂ) ?_ (by simp) (fun a b _ _ ha hb => by show ⟪a + b, y⟫_ℂ = ⟪a + b, z⟫_ℂ; rw [inner_add_left, inner_add_left, ha, hb]) (fun c a _ ha => by show ⟪c • a, y⟫_ℂ = ⟪c • a, z⟫_ℂ; rw [inner_smul_left, inner_smul_left, ha]) hw
  rintro _ ⟨f, rfl⟩; exact h f

omit [DecidableEq X] in
/-- What is done to the places is done to the universe, if it keeps the products. -/
theorem Product.lift [CompleteSpace J] (t : Product τ) {F : (X → K) → X → K} (onto : Function.Surjective F) (keep : ∀ f g, ∏ x, ⟪F f x, F g x⟫_ℂ = ∏ x, ⟪f x, g x⟫_ℂ) : ∃ W : J →ₗᵢ[ℂ] J, ∀ f, W (τ f) = τ (F f) := by
  let a : ((X → K) →₀ ℂ) →ₗ[ℂ] J := Finsupp.linearCombination ℂ τ
  let b : ((X → K) →₀ ℂ) →ₗ[ℂ] J := Finsupp.linearCombination ℂ fun f => τ (F f)
  have iso : ∀ c, ‖a c‖ = ‖b c‖ := fun c => by
    have : ⟪a c, a c⟫_ℂ = ⟪b c, b c⟫_ℂ := by
      show ⟪Finsupp.linearCombination ℂ τ c, Finsupp.linearCombination ℂ τ c⟫_ℂ = ⟪Finsupp.linearCombination ℂ (fun f => τ (F f)) c, Finsupp.linearCombination ℂ (fun f => τ (F f)) c⟫_ℂ
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, t.inner, keep]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast this)
  have ra : (Set.range a) = (Submodule.span ℂ (Set.range τ) : Set J) := by rw [← Finsupp.range_linearCombination]; rfl
  have rb : (Set.range b) = (Submodule.span ℂ (Set.range τ) : Set J) := by
    rw [← onto.range_comp τ, ← Finsupp.range_linearCombination]; rfl
  obtain ⟨W, hW⟩ := exists_unitary a b iso (by rw [DenseRange, ra]; exact t.all) (by rw [DenseRange, rb]; exact t.all)
  refine ⟨W.toLinearIsometry, fun f => ?_⟩
  have := hW (Finsupp.single f 1)
  simpa [a, b, Finsupp.linearCombination_single] using this

omit [DecidableEq X] in
/-- **The clocks of all places.** Let each place have its motion `V x`. There are clocks at all places that move the state of each place by its own motion. -/
theorem exists_places [CompleteSpace J] (t : Product τ) {V : X → ℝ → K →ₗᵢ[ℂ] K} (m : ∀ x, Motion (V x)) : ∃ U : (X → ℝ) → J →ₗᵢ[ℂ] J, Places U ∧ ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x) := by
  choose U hU using fun a : X → ℝ => t.lift (F := fun f x => V x (a x) (f x)) (fun g => ⟨fun x => V x (-a x) (g x), funext fun x => (m x).back _ _⟩) fun f g => Finset.prod_congr rfl fun x _ => (V x (a x)).inner_map_map _ _
  refine ⟨U, ⟨fun y => ?_, fun a b y => ?_, fun y => ?_⟩, hU⟩
  · refine t.every (A := (U 0).toContinuousLinearMap) (B := ContinuousLinearMap.id ℂ J) (fun f => ?_) y
    show U 0 (τ f) = τ f
    rw [hU]; exact congrArg τ (funext fun x => (m x).none _)
  · refine t.every (A := (U (a + b)).toContinuousLinearMap) (B := (U a).toContinuousLinearMap ∘L (U b).toContinuousLinearMap) (fun f => ?_) y
    show U (a + b) (τ f) = U a (U b (τ f))
    rw [hU, hU, hU]; exact congrArg τ (funext fun x => (m x).add _ _ _)
  · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, ε0, he⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨z, hz, h⟩ := Metric.mem_closure_iff.mp (t.all y) ε ε0
    refine ⟨fun a => U a z, ?_, fun a => he (by rw [(U a).dist_map]; exact h)⟩
    refine Submodule.span_induction (p := fun z _ => Continuous fun a => U a z) ?_ (by simp only [map_zero]; exact continuous_const) (fun a b _ _ ha hb => by simp only [map_add]; exact ha.add hb) (fun c a _ ha => by simp only [map_smul]; exact ha.const_smul c) hz
    rintro _ ⟨f, rfl⟩
    simp only [hU]
    exact t.cont.comp (continuous_pi fun x => ((m x).cont (f x)).comp (continuous_apply x))

omit [DecidableEq X] in
/-- There is only one such family of clocks. -/
theorem only_one (t : Product τ) {V : X → ℝ → K →ₗᵢ[ℂ] K} {U U' : (X → ℝ) → J →ₗᵢ[ℂ] J} (h : ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) (h' : ∀ a f, U' a (τ f) = τ fun x => V x (a x) (f x)) : U = U' :=
  funext fun a => LinearIsometry.ext fun y => t.every (A := (U a).toContinuousLinearMap) (B := (U' a).toContinuousLinearMap) (fun f => (h a f).trans (h' a f).symm) y

/-- **New names for the places.** If places with the same motion are exchanged, the clocks go along. -/
theorem exists_names [CompleteSpace J] (t : Product τ) {V : X → ℝ → K →ₗᵢ[ℂ] K} {U : (X → ℝ) → J →ₗᵢ[ℂ] J} (hU : ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) {G : Type*} [Group G] [MulAction G X] (same : ∀ (g : G) x, V (g • x) = V x) :
    ∃ P : G → J →ₗᵢ[ℂ] J, Renames U P ∧ ∀ g f, P g (τ f) = τ fun x => f (g⁻¹ • x) := by
  choose P hP using fun g : G => t.lift (F := fun f x => f (g⁻¹ • x)) (fun f => ⟨fun x => f (g • x), funext fun x => by simp⟩) fun f h => Fintype.prod_equiv (MulAction.toPerm g⁻¹) _ _ fun x => rfl
  refine ⟨P, ⟨fun g h y => ?_, fun g x s y => ?_⟩, hP⟩
  · refine t.every (A := (P (g * h)).toContinuousLinearMap) (B := (P g).toContinuousLinearMap ∘L (P h).toContinuousLinearMap) (fun f => ?_) y
    show P (g * h) (τ f) = P g (P h (τ f))
    rw [hP, hP, hP]; exact congrArg τ (funext fun x => by rw [mul_inv_rev, mul_smul])
  · refine t.every (A := (P g).toContinuousLinearMap ∘L (along U (only x) s).toContinuousLinearMap) (B := (along U (only (g • x)) s).toContinuousLinearMap ∘L (P g).toContinuousLinearMap) (fun f => ?_) y
    show P g (U (s • only x) (τ f)) = U (s • only (g • x)) (P g (τ f))
    rw [hU, hP, hP, hU]
    refine congrArg τ (funext fun z => ?_)
    have e : (s • only x : X → ℝ) (g⁻¹ • z) = (s • only (g • x) : X → ℝ) z := by
      simp only [Pi.smul_apply, only, Pi.single_apply, inv_smul_eq_iff]
    rw [e, same]

/-- One factor, all others kept. -/
theorem factor (g f : X → K) (x : X) (u : K) : ∏ y, ⟪g y, Function.update f x u y⟫_ℂ = ⟪g x, u⟫_ℂ * ∏ y ∈ Finset.univ.erase x, ⟪g y, f y⟫_ℂ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]

/-- The state of the universe as the state of the place `x` varies. -/
noncomputable def slot (t : Product τ) (f : X → K) (x : X) : K →L[ℂ] J :=
  LinearMap.mkContinuous { toFun := fun u => τ (Function.update f x u)
                           map_add' := fun u v => t.same fun g => by rw [inner_add_right, t.inner, t.inner, t.inner, factor, factor, factor, inner_add_right]; ring
                           map_smul' := fun c u => t.same fun g => by rw [RingHom.id_apply, inner_smul_right, t.inner, t.inner, factor, factor, inner_smul_right]; ring } (∏ y ∈ Finset.univ.erase x, ‖f y‖) fun u => by
    show ‖τ (Function.update f x u)‖ ≤ _
    rw [t.norm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self, mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]) (norm_nonneg _)

variable {V : X → ℝ → K →ₗᵢ[ℂ] K} {U : (X → ℝ) → J →ₗᵢ[ℂ] J}

/-- The energy of the place `x` acts on the state of this place. -/
theorem energy_at (t : Product τ) (m : ∀ x, Motion (V x)) (hU : ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) {f : X → K} (x : X) (h : f x ∈ Dom (V x)) :
    ∃ h' : τ f ∈ Dom (along U (only x)), gen (along U (only x)) ⟨τ f, h'⟩ = τ (Function.update f x (gen (V x) ⟨f x, h⟩)) := by
  refine gen_eq ?_
  have d := ((slot t f x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_gen ⟨f x, h⟩)
  have e : (slot t f x).restrictScalars ℝ (-Complex.I • gen (V x) ⟨f x, h⟩) = -Complex.I • τ (Function.update f x (gen (V x) ⟨f x, h⟩)) := (slot t f x).map_smul _ _
  rw [e] at d
  refine d.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show U (s • only x) (τ f) = τ (Function.update f x (V x s (f x)))
  rw [hU]
  refine congrArg τ (funext fun y => ?_)
  by_cases c : y = x
  · subst c; simp [only]
  · rw [Function.update_of_ne c]; simp [only, Pi.single_eq_of_ne c, (m y).none]

/-- If the state of a place comes back up to a number, it also comes back. -/
theorem returns {W : ℝ → K →ₗᵢ[ℂ] K} (m : Motion W) {k : K} (k1 : ‖k‖ = 1) {s : ℕ → ℝ} (far : Tendsto (fun n => |s n|) atTop atTop) (h : Tendsto (fun n => ‖⟪k, W (s n) k⟫_ℂ‖) atTop (𝓝 1)) :
    ∃ s' : ℕ → ℝ, Tendsto (fun n => |s' n|) atTop atTop ∧ Tendsto (fun n => W (s' n) k) atTop (𝓝 k) := by
  obtain ⟨c, -, φ, φm, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n => ⟪k, W (s n) k⟫_ℂ) fun n => by
    rw [mem_closedBall_zero_iff]
    have := norm_inner_le_norm (𝕜 := ℂ) k (W (s n) k)
    rwa [(W (s n)).norm_map, k1, one_mul] at this
  have c1 : ‖c‖ = 1 := tendsto_nhds_unique hc.norm (h.comp φm.tendsto_atTop)
  have lim : Tendsto (fun n => W (s (φ n)) k) atTop (𝓝 (c • k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ n, ‖W (s (φ n)) k - c • k‖ = √(2 - 2 * (conj c * ⟪k, W (s (φ n)) k⟫_ℂ).re) := fun n => by
      have := norm_sub_sq (𝕜 := ℂ) (c • k) (W (s (φ n)) k)
      rw [norm_smul, c1, (W _).norm_map, k1, inner_smul_left] at this
      rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (c • k - _)), this]
      congr 1
      show _ - 2 * (conj c * _ : ℂ).re + _ = _
      ring
    have l : Tendsto (fun n => √(2 - 2 * (conj c * ⟪k, W (s (φ n)) k⟫_ℂ).re)) atTop (𝓝 √(2 - 2 * (conj c * c).re)) :=
      ((continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id)))).sqrt.tendsto c).comp hc
    rw [Complex.conj_mul', c1] at l
    simp only [e]
    simpa using l
  have farφ := far.comp φm.tendsto_atTop
  have ch : ∀ i : ℕ, ∃ n, i ≤ n ∧ |s (φ i)| + i ≤ |s (φ n)| := fun i => ((eventually_ge_atTop i).and (farφ.eventually_ge_atTop _)).exists
  choose n hn hs using ch
  refine ⟨fun i => s (φ (n i)) - s (φ i), ?_, ?_⟩
  · refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
    have := abs_sub_abs_le_abs_sub (s (φ (n i))) (s (φ i))
    linarith [hs i]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ i, ‖W (s (φ (n i)) - s (φ i)) k - k‖ = ‖W (s (φ (n i))) k - W (s (φ i)) k‖ := fun i => by
      rw [← (W (s (φ i))).norm_map, map_sub, ← m.add, add_sub_cancel]
    simp only [e]
    have := (lim.comp (tendsto_atTop_mono hn tendsto_id)).sub lim
    rw [sub_self] at this
    simpa using this.norm

/-- What is asked of the motion of one place. There are states on which its energy is as small as one likes, and one state never comes back. -/
structure Runs (W : ℝ → K →ₗᵢ[ℂ] K) : Prop where
  motion : Motion W
  null : ∀ ε : ℝ, 0 < ε → ∃ k : Dom W, ‖k‖ = 1 ∧ ‖gen W k‖ ≤ ε
  away : ∃ k : Dom W, Away W (ins W) k

theorem common (t : Product τ) (m : ∀ x, Motion (V x)) (hU : ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) {f : X → K} (h : ∀ x, f x ∈ Dom (V x)) : τ f ∈ Common U :=
  mem_common.mpr fun x => (energy_at t m hU x (h x)).1

/-- **At all places at once the energy can be as small as one likes**, in a state that does not depend on the names of the places. -/
theorem null (t : Product τ) (w : ∀ x, Runs (V x)) (hU : ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) {G : Type*} [Group G] [MulAction G X] (same : ∀ (g : G) x, V (g • x) = V x) {P : G → J →ₗᵢ[ℂ] J} (hP : ∀ g f, P g (τ f) = τ fun x => f (g⁻¹ • x)) : Null U P := fun ε ε0 => by
  have ch : ∀ W : ℝ → K →ₗᵢ[ℂ] K, ∃ k : K, (∃ x, V x = W) → ‖k‖ = 1 ∧ ∃ h : k ∈ Dom W, ‖gen W ⟨k, h⟩‖ ≤ ε := fun W => by
    by_cases q : ∃ x, V x = W
    · obtain ⟨x, rfl⟩ := q
      obtain ⟨k, k1, h⟩ := (w x).null ε ε0
      exact ⟨k, fun _ => ⟨k1, k.2, h⟩⟩
    · exact ⟨0, fun h => absurd h q⟩
  choose k hk using ch
  let f : X → K := fun x => k (V x)
  have f1 : ∀ x, ‖f x‖ = 1 := fun x => (hk (V x) ⟨x, rfl⟩).1
  refine ⟨τ f, by rw [t.norm, Finset.prod_congr rfl fun x _ => f1 x, Finset.prod_const_one], fun g => ?_, fun x => ?_⟩
  · rw [hP]
    exact congrArg τ (funext fun x => congrArg k (by rw [← same g (g⁻¹ • x), smul_inv_smul]))
  · obtain ⟨h, small⟩ := (hk (V x) ⟨x, rfl⟩).2
    obtain ⟨h', e⟩ := energy_at t (fun x => (w x).motion) hU (f := f) x h
    refine ⟨h', ?_⟩
    rw [e, t.norm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self, Finset.prod_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy), f1], Finset.prod_const_one, mul_one]
    exact small

/-- **Whichever clocks run, some state never comes back**: one in which a place whose clock runs is in a state that never comes back. -/
theorem away (t : Product τ) (w : ∀ x, Runs (V x)) (hU : ∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) {N : X → ℝ} (N0 : N ≠ 0) : ∃ d : Common U, Away (along U N) (Common U).subtypeₗᵢ d := by
  obtain ⟨x₀, hx⟩ : ∃ x, N x ≠ 0 := by
    by_contra q; push_neg at q; exact N0 (funext q)
  -- A state of each place with the length one, which never comes back.
  have ch : ∀ x, ∃ k : K, ‖k‖ = 1 ∧ k ∈ Dom (V x) ∧ ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → ¬Tendsto (fun n => V x (s n) k) atTop (𝓝 k) := fun x => by
    obtain ⟨k, hk⟩ := (w x).away
    have k0 : ‖(k : K)‖ ≠ 0 := fun z => by
      refine hk (fun n => n) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) ?_
      show Tendsto (fun n : ℕ => V x n (k : K)) atTop (𝓝 (k : K))
      rw [norm_eq_zero.mp z]; simp only [map_zero]; exact tendsto_const_nhds
    refine ⟨((‖(k : K)‖⁻¹ : ℝ) : ℂ) • (k : K), ?_, (Dom (V x)).smul_mem _ k.2, fun s hs lim => hk s hs ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ k0]
    · have := lim.const_smul ((‖(k : K)‖ : ℝ) : ℂ)
      simp only [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ k0, Complex.ofReal_one, one_smul] at this
      exact this
  choose f f1 fd far using ch
  refine ⟨⟨τ f, common t (fun x => (w x).motion) hU fd⟩, fun s hs lim => ?_⟩
  have lim : Tendsto (fun n => U (s n • N) (τ f)) atTop (𝓝 (τ f)) := lim
  have n1 : ‖τ f‖ = 1 := by rw [t.norm, Finset.prod_congr rfl fun x _ => f1 x, Finset.prod_const_one]
  -- Then the place `x₀` comes back up to a number.
  have p : Tendsto (fun n => ‖⟪τ f, U (s n • N) (τ f)⟫_ℂ‖) atTop (𝓝 1) := by
    have := ((innerSL ℂ (τ f)).continuous.tendsto (τ f)).comp lim
    have := this.norm
    simp only [innerSL_apply, inner_self_eq_norm_sq_to_K, n1] at this
    simpa using this
  have q : ∀ n, ‖⟪τ f, U (s n • N) (τ f)⟫_ℂ‖ ≤ ‖⟪f x₀, V x₀ (s n * N x₀) (f x₀)⟫_ℂ‖ := fun n => by
    rw [hU, t.inner, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀)]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun y _ => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(V y _).norm_map, f1, one_mul]
  have b : ∀ n, ‖⟪f x₀, V x₀ (s n * N x₀) (f x₀)⟫_ℂ‖ ≤ 1 := fun n => (norm_inner_le_norm _ _).trans (by rw [(V x₀ _).norm_map, f1, one_mul])
  obtain ⟨s', hs', back⟩ := returns (w x₀).motion (f1 x₀) (s := fun n => s n * N x₀) (by simp only [abs_mul]; exact hs.atTop_mul_const (abs_pos.mpr hx)) (tendsto_of_tendsto_of_tendsto_of_le_of_le p tendsto_const_nhds q b)
  exact far x₀ s' hs' back

/-- What the theorems say about places that do not act on each other. `U` are the clocks of the places, and `P` exchanges places with the same motion.
    There is a state `ψ` that obeys the constraint of every single place and does not depend on the names of the places. In every such state almost all questions tell time and law, for ever, whatever the rates at which the clocks run, as long as one of them runs. This holds for any finite number of choices of the rates at once, and for each choice any two questions share one time. -/
def Everywhen (τ : (X → K) → J) (V : X → ℝ → K →ₗᵢ[ℂ] K) (G : Type*) [Group G] [Fintype G] [MulAction G X] : Prop :=
  ∃ (U : (X → ℝ) → J →ₗᵢ[ℂ] J) (P : G → J →ₗᵢ[ℂ] J) (p : Places U) (r : Renames U P), (∀ a f, U a (τ f) = τ fun x => V x (a x) (f x)) ∧ (∀ g f, P g (τ f) = τ fun x => f (g⁻¹ • x)) ∧ (∃ ψ, Obeys p r ψ) ∧
    ∀ ψ, Obeys p r ψ → ∀ (B : Type) [Fintype B] (N : B → X → ℝ), (∀ b, N b ≠ 0) → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → Common U | ∀ b, (∀ s, Tells (along U (N b)) (Common U).subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (along U (N b)) (Common U).subtypeₗᵢ (q s) (q s')}

/-- **All constraints, and time at every place.** -/
theorem emerges [CompleteSpace J] (t : Product τ) (w : ∀ x, Runs (V x)) {G : Type*} [Group G] [Fintype G] [MulAction G X] (same : ∀ (g : G) x, V (g • x) = V x) : Everywhen τ V G := by
  obtain ⟨U, p, hU⟩ := exists_places t fun x => (w x).motion
  obtain ⟨P, r, hP⟩ := exists_names t hU same
  exact ⟨U, P, p, r, hU, hP, exists_state p r (null t w hU same hP), fun ψ o B _ N hN S _ k => time p o (fun b => away t w hU (hN b)) k⟩

section universes
open Kasner Founded Curved Bianchi

variable {I : Type*} [Fintype I] [DecidableEq I] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] K}

/-- One place of a curved universe. -/
theorem runs {c : I → ℝ} {W : (I → ℝ) → ℝ} (cW : Continuous W) (c0 : ∀ i, c i ≠ 0) {p : I → ℝ} (p0 : p ≠ 0) (fade : Walls.Fading (fun x => (W x : ℂ)) p) [CompleteSpace K] {M : ℝ → K →ₗᵢ[ℂ] K} (e : Energy j (rule c W) M) : Runs M where
  motion := ⟨e.none, e.add, e.cont⟩
  null _ ε0 := Curved.null cW e fade ε0
  away := by
    obtain ⟨O, o, m, T, K, K0, f⟩ := Walls.fades (A := Unit) (ι := ins M) (H := gen M) (j := j) (c := c) (W := fun _ x => (W x : ℂ)) (fun _ => Complex.continuous_ofReal.comp cW) (N := fun _ => j.toLinearMap) (C := fun _ => 1) (fun _ f => by rw [one_mul]; exact (j.norm_map f).le)
      (fun f g h fs hg hh => by
        obtain ⟨d, hd, e⟩ := e.gen (f := f) (g := g + h ()) fs fun x => by rw [add_at, hg, hh]; rfl
        exact ⟨d, hd, by rw [e, map_add]; simp⟩) (fun _ => fade)
    obtain ⟨ψ, -, still⟩ := unchanging e.none e.add e.cont fun _ ε0 => Curved.null cW e fade ε0
    exact Origin.away (Solved.world e.none e.add e.cont still) c0 o m p0 K0 f

/-- **A Mixmaster universe at every place.** Space is closed and curved at each place and expands there at different rates in different directions, with a field that acts on itself in any way `P x` that grows at most exponentially, and any cosmological constant. All of this may differ from place to place. The constraint has to hold at every single place. -/
theorem mixmaster [CompleteSpace K] [CompleteSpace J] {j : State (volume : Measure (Fin 4 → ℝ)) →ₗᵢ[ℂ] K} (dense : DenseRange j) (t : Product τ) (κ : X → ℝ) {P : X → ℝ → ℝ} (cP : ∀ x, Continuous (P x)) {C b : ℝ} (b0 : 0 ≤ b) (hP : ∀ x y, |P x y| ≤ C * Real.exp (b * |y|)) :
    let rule := fun x => rule ![-1, 1, 1, 1] fun q => κ x * nine q + Real.exp (6 * q 0) * P x (q 3)
    (∃ V : X → ℝ → K →ₗᵢ[ℂ] K, ∀ x, Energy j (rule x) (V x)) ∧
    ∀ V : X → ℝ → K →ₗᵢ[ℂ] K, (∀ x, Energy j (rule x) (V x)) → ∀ (G : Type) [Group G] [Fintype G] [MulAction G X], (∀ (g : G) x, V (g • x) = V x) → Everywhen τ V G := by
  refine ⟨?_, fun V e G _ _ _ same => emerges t (fun x => ?_) same⟩
  · choose V hV using fun x => (Bianchi.mixmaster dense (κ x) (cP x) b0 (hP x)).1
    exact ⟨V, hV⟩
  · exact runs (by have := cP x; unfold nine; fun_prop) (fun i => by fin_cases i <;> norm_num) (back 0) (((nine_fades (κ x)).add (field_fades (a := 0) (f := 3) (by decide) b0 (hP x))).congr fun x => by push_cast; ring) (e x)

end universes

#print axioms Product.lift
#print axioms exists_places
#print axioms only_one
#print axioms exists_names
#print axioms energy_at
#print axioms returns
#print axioms emerges
#print axioms mixmaster
end Separated
