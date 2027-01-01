import Separated

/- Infinitely many places, each with its own constraint. The places do not act on each other. All but finitely many of them are in a given state `e x`, and the clocks of any finite number of places can be set forward. One state obeys the constraints of all places: the product of states that obey the constraint of one place. -/
namespace Everyplace
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory Separated
open scoped InnerProductSpace Topology ComplexConjugate

variable {X : Type*} [DecidableEq X] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- A state for each place. All places but finitely many are in the state `e x`. -/
def Fam (e : X → K) : Type _ := {f : X → K // ∃ F : Finset X, ∀ x, x ∉ F → f x = e x}

/-- **The product of infinitely many places.** `τ f` is the state of the universe in which the place `x` is in the state `f x`. The sums of such states come close to every state. This is von Neumann's product for the given states `e x`. -/
structure Product (e : X → K) (τ : Fam e → J) : Prop where
  unit : ∀ x, ‖e x‖ = 1
  inner : ∀ (F : Finset X) (f g : Fam e), (∀ x, x ∉ F → f.1 x = e x) → (∀ x, x ∉ F → g.1 x = e x) → ⟪τ f, τ g⟫_ℂ = ∏ x ∈ F, ⟪f.1 x, g.1 x⟫_ℂ
  all : Dense (Submodule.span ℂ (Set.range τ) : Set J)

variable {e : X → K} {τ : Fam e → J}

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem two (f g : Fam e) : ∃ F : Finset X, (∀ x, x ∉ F → f.1 x = e x) ∧ ∀ x, x ∉ F → g.1 x = e x := by
  obtain ⟨F, hF⟩ := f.2
  obtain ⟨G, hG⟩ := g.2
  exact ⟨F ∪ G, fun x hx => hF x fun h => hx (Finset.mem_union_left _ h), fun x hx => hG x fun h => hx (Finset.mem_union_right _ h)⟩

omit [DecidableEq X] in
theorem Product.norm (t : Product e τ) {F : Finset X} {f : Fam e} (h : ∀ x, x ∉ F → f.1 x = e x) : ‖τ f‖ = ∏ x ∈ F, ‖f.1 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp ?_
  have := t.inner F f f h h
  simp only [inner_self_eq_norm_sq_to_K] at this
  rw [← Finset.prod_pow]
  exact_mod_cast this

omit [DecidableEq X] in
/-- If finitely many places change without jumps, so does the universe. -/
theorem Product.cont (t : Product e τ) {Y : Type*} [TopologicalSpace Y] (F : Finset X) {f : Y → Fam e} (h : ∀ y x, x ∉ F → (f y).1 x = e x) (c : ∀ x, Continuous fun y => (f y).1 x) : Continuous fun y => τ (f y) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have q : ∀ y, ‖τ (f y) - τ (f z)‖ = √(‖∏ x ∈ F, ⟪(f y).1 x, (f y).1 x⟫_ℂ - ∏ x ∈ F, ⟪(f y).1 x, (f z).1 x⟫_ℂ - ∏ x ∈ F, ⟪(f z).1 x, (f y).1 x⟫_ℂ + ∏ x ∈ F, ⟪(f z).1 x, (f z).1 x⟫_ℂ‖) := fun y => by
    rw [← t.inner F _ _ (h y) (h y), ← t.inner F _ _ (h y) (h z), ← t.inner F _ _ (h z) (h y), ← t.inner F _ _ (h z) (h z), show ⟪τ (f y), τ (f y)⟫_ℂ - ⟪τ (f y), τ (f z)⟫_ℂ - ⟪τ (f z), τ (f y)⟫_ℂ + ⟪τ (f z), τ (f z)⟫_ℂ = ⟪τ (f y) - τ (f z), τ (f y) - τ (f z)⟫_ℂ by simp only [inner_sub_left, inner_sub_right]; ring, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, Real.sqrt_sq (norm_nonneg _)]
  have c' : Continuous fun y => √(‖∏ x ∈ F, ⟪(f y).1 x, (f y).1 x⟫_ℂ - ∏ x ∈ F, ⟪(f y).1 x, (f z).1 x⟫_ℂ - ∏ x ∈ F, ⟪(f z).1 x, (f y).1 x⟫_ℂ + ∏ x ∈ F, ⟪(f z).1 x, (f z).1 x⟫_ℂ‖) := by
    refine ((((?_ : Continuous _).sub ?_).sub ?_).add continuous_const).norm.sqrt
    · exact continuous_finset_prod _ fun x _ => (c x).inner (c x)
    · exact continuous_finset_prod _ fun x _ => (c x).inner continuous_const
    · exact continuous_finset_prod _ fun x _ => continuous_const.inner (c x)
  have := c'.tendsto z
  simp only [← q] at this
  simpa using this

section span
variable {Q : Type*} {σ : Q → J} (all : Dense (Submodule.span ℂ (Set.range σ) : Set J))
include all

/-- What holds for the states `σ f`, for sums and for limits, holds for all states. -/
theorem every {A B : J →L[ℂ] J} (h : ∀ f, A (σ f) = B (σ f)) (y : J) : A y = B y := by
  refine closure_minimal (t := {y | A y = B y}) (fun y hy => ?_) (isClosed_eq A.continuous B.continuous) (all y)
  refine Submodule.span_induction (p := fun y _ => A y = B y) ?_ (by simp) (fun a b _ _ ha hb => by show A (a + b) = B (a + b); rw [map_add, map_add, ha, hb]) (fun c a _ ha => by show A (c • a) = B (c • a); rw [map_smul, map_smul, ha]) hy
  rintro _ ⟨f, rfl⟩; exact h f

theorem same {y z : J} (h : ∀ f, ⟪σ f, y⟫_ℂ = ⟪σ f, z⟫_ℂ) : y = z := by
  refine ext_inner_left ℂ fun w => ?_
  refine closure_minimal (t := {w | ⟪w, y⟫_ℂ = ⟪w, z⟫_ℂ}) (fun w hw => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) (all w)
  refine Submodule.span_induction (p := fun w _ => ⟪w, y⟫_ℂ = ⟪w, z⟫_ℂ) ?_ (by simp) (fun a b _ _ ha hb => by show ⟪a + b, y⟫_ℂ = ⟪a + b, z⟫_ℂ; rw [inner_add_left, inner_add_left, ha, hb]) (fun c a _ ha => by show ⟪c • a, y⟫_ℂ = ⟪c • a, z⟫_ℂ; rw [inner_smul_left, inner_smul_left, ha]) hw
  rintro _ ⟨f, rfl⟩; exact h f

/-- What keeps the products of the states `σ f` is done by a symmetry. -/
theorem lift [CompleteSpace J] {F : Q → Q} (onto : Function.Surjective F) (keep : ∀ f g, ⟪σ (F f), σ (F g)⟫_ℂ = ⟪σ f, σ g⟫_ℂ) : ∃ W : J →ₗᵢ[ℂ] J, ∀ f, W (σ f) = σ (F f) := by
  let a : (Q →₀ ℂ) →ₗ[ℂ] J := Finsupp.linearCombination ℂ σ
  let b : (Q →₀ ℂ) →ₗ[ℂ] J := Finsupp.linearCombination ℂ fun f => σ (F f)
  have iso : ∀ c, ‖a c‖ = ‖b c‖ := fun c => by
    have : ⟪a c, a c⟫_ℂ = ⟪b c, b c⟫_ℂ := by
      show ⟪Finsupp.linearCombination ℂ σ c, Finsupp.linearCombination ℂ σ c⟫_ℂ = ⟪Finsupp.linearCombination ℂ (fun f => σ (F f)) c, Finsupp.linearCombination ℂ (fun f => σ (F f)) c⟫_ℂ
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, keep]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast this)
  have ra : (Set.range a) = (Submodule.span ℂ (Set.range σ) : Set J) := by rw [← Finsupp.range_linearCombination]; rfl
  have rb : (Set.range b) = (Submodule.span ℂ (Set.range σ) : Set J) := by
    rw [← onto.range_comp σ, ← Finsupp.range_linearCombination]; rfl
  obtain ⟨W, hW⟩ := exists_unitary a b iso (by rw [DenseRange, ra]; exact all) (by rw [DenseRange, rb]; exact all)
  refine ⟨W.toLinearIsometry, fun f => ?_⟩
  have := hW (Finsupp.single f 1)
  simpa [a, b, Finsupp.linearCombination_single] using this

end span

/-! ### The clocks -/

/-- **Clocks at all places.** `U a` sets the clock at each place `x` forward by `a x`. This is zero but at finitely many places. -/
structure Places (U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ y, U 0 y = y
  add : ∀ a b y, U (a + b) y = U a (U b y)
  cont : ∀ N y, Continuous fun s : ℝ => U (s • N) y

/-- The motion when the clock at `x` runs at the rate `N x`. -/
noncomputable def along (U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J) (N : X →₀ ℝ) (s : ℝ) : J →ₗᵢ[ℂ] J := U (s • N)

variable {U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J}

omit [DecidableEq X] in
theorem Places.motion (p : Places U) (N : X →₀ ℝ) : Motion (along U N) where
  none y := by show U ((0 : ℝ) • N) y = y; rw [zero_smul, p.none]
  add s t y := by show U ((s + t) • N) y = U (s • N) (U (t • N) y); rw [add_smul, p.add]
  cont y := p.cont N y

variable {V : X → ℝ → K →ₗᵢ[ℂ] K}

/-- Each place is moved by its own clock. -/
def step (m : ∀ x, Motion (V x)) (a : X →₀ ℝ) (f : Fam e) : Fam e := ⟨fun x => V x (a x) (f.1 x), by
  obtain ⟨F, hF⟩ := f.2
  refine ⟨F ∪ a.support, fun x hx => ?_⟩
  rw [Finset.mem_union, not_or] at hx
  show V x (a x) (f.1 x) = e x
  rw [Finsupp.notMem_support_iff.mp hx.2, (m x).none, hF x hx.1]⟩

theorem step_off (m : ∀ x, Motion (V x)) (a : X →₀ ℝ) {f : Fam e} {F : Finset X} (h : ∀ x, x ∉ F → f.1 x = e x) (x : X) (hx : x ∉ F ∪ a.support) : (step m a f).1 x = e x := by
  rw [Finset.mem_union, not_or] at hx
  show V x (a x) (f.1 x) = e x
  rw [Finsupp.notMem_support_iff.mp hx.2, (m x).none, h x hx.1]

/-- **The clocks of all places.** Let each place have its motion `V x`. There are clocks at all places that move the state of each place by its own motion. -/
theorem exists_places [CompleteSpace J] (t : Product e τ) (m : ∀ x, Motion (V x)) : ∃ U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J, Places U ∧ ∀ a f, U a (τ f) = τ (step m a f) := by
  choose U hU using fun a : X →₀ ℝ => lift t.all (F := step m a) (fun g => ⟨step m (-a) g, Subtype.ext (funext fun x => (m x).back _ _)⟩) fun f g => by
    obtain ⟨F, hf, hg⟩ := two f g
    rw [t.inner (F ∪ a.support) _ _ (step_off m a hf) (step_off m a hg), t.inner (F ∪ a.support) f g (fun x hx => hf x fun h => hx (Finset.mem_union_left _ h)) fun x hx => hg x fun h => hx (Finset.mem_union_left _ h)]
    exact Finset.prod_congr rfl fun x _ => (V x (a x)).inner_map_map _ _
  refine ⟨U, ⟨fun y => ?_, fun a b y => ?_, fun N y => ?_⟩, hU⟩
  · refine every t.all (A := (U 0).toContinuousLinearMap) (B := ContinuousLinearMap.id ℂ J) (fun f => ?_) y
    show U 0 (τ f) = τ f
    rw [hU]; exact congrArg τ (Subtype.ext (funext fun x => (m x).none _))
  · refine every t.all (A := (U (a + b)).toContinuousLinearMap) (B := (U a).toContinuousLinearMap ∘L (U b).toContinuousLinearMap) (fun f => ?_) y
    show U (a + b) (τ f) = U a (U b (τ f))
    rw [hU, hU, hU]; exact congrArg τ (Subtype.ext (funext fun x => (m x).add _ _ _))
  · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, ε0, he⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨z, hz, h⟩ := Metric.mem_closure_iff.mp (t.all y) ε ε0
    refine ⟨fun s => U (s • N) z, ?_, fun s => he (by rw [(U _).dist_map]; exact h)⟩
    refine Submodule.span_induction (p := fun z _ => Continuous fun s : ℝ => U (s • N) z) ?_ (by simp only [map_zero]; exact continuous_const) (fun a b _ _ ha hb => by simp only [map_add]; exact ha.add hb) (fun c a _ ha => by simp only [map_smul]; exact ha.const_smul c) hz
    rintro _ ⟨f, rfl⟩
    simp only [hU]
    obtain ⟨F, hF⟩ := f.2
    refine t.cont (F ∪ N.support) (fun s x hx => ?_) fun x => ((m x).cont (f.1 x)).comp (continuous_id.mul continuous_const)
    exact step_off m _ hF x fun h => hx ((Finset.mem_union.mp h).elim (Finset.mem_union_left _) fun h => Finset.mem_union_right _ (Finsupp.support_smul h))

/-- The state of the place `x` is replaced by `u`. -/
def put (f : Fam e) (x : X) (u : K) : Fam e := ⟨Function.update f.1 x u, by
  obtain ⟨F, hF⟩ := f.2
  refine ⟨insert x F, fun y hy => ?_⟩
  rw [Finset.mem_insert, not_or] at hy
  rw [Function.update_of_ne hy.1, hF y hy.2]⟩

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem put_off {f : Fam e} {x : X} {u : K} {F : Finset X} (hx : x ∈ F) (h : ∀ y, y ∉ F → f.1 y = e y) (y : X) (hy : y ∉ F) : (put f x u).1 y = e y := by
  show Function.update f.1 x u y = e y
  rw [Function.update_of_ne (fun q => hy (by rw [q]; exact hx)), h y hy]

/-- One factor, all others kept. -/
theorem factor (t : Product e τ) {F : Finset X} {f g : Fam e} (hf : ∀ y, y ∉ F → f.1 y = e y) (hg : ∀ y, y ∉ F → g.1 y = e y) {x : X} (hx : x ∈ F) (u : K) : ⟪τ g, τ (put f x u)⟫_ℂ = ⟪g.1 x, u⟫_ℂ * ∏ y ∈ F.erase x, ⟪g.1 y, f.1 y⟫_ℂ := by
  rw [t.inner F _ _ hg (put_off hx hf), ← Finset.mul_prod_erase _ _ hx]
  congr 1
  · show ⟪g.1 x, Function.update f.1 x u x⟫_ℂ = _
    rw [Function.update_self]
  · refine Finset.prod_congr rfl fun y hy => ?_
    show ⟪g.1 y, Function.update f.1 x u y⟫_ℂ = _
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]

/-- The state of the universe as the state of the place `x` varies. -/
theorem slot (t : Product e τ) (f : Fam e) (x : X) : ∃ A : K →L[ℂ] J, ∀ u, A u = τ (put f x u) := by
  have fac : ∀ g : Fam e, ∃ z : ℂ, ∀ u, ⟪τ g, τ (put f x u)⟫_ℂ = ⟪g.1 x, u⟫_ℂ * z := fun g => by
    obtain ⟨F, hf, hg⟩ := two f g
    exact ⟨_, factor t (F := insert x F) (fun y hy => hf y fun h => hy (Finset.mem_insert_of_mem h)) (fun y hy => hg y fun h => hy (Finset.mem_insert_of_mem h)) (Finset.mem_insert_self x F)⟩
  obtain ⟨F, hF⟩ := f.2
  let L : K →ₗ[ℂ] J := { toFun := fun u => τ (put f x u)
                         map_add' := fun u v => same t.all fun g => by obtain ⟨z, hz⟩ := fac g; rw [inner_add_right, hz, hz, hz, inner_add_right]; ring
                         map_smul' := fun c u => same t.all fun g => by obtain ⟨z, hz⟩ := fac g; rw [RingHom.id_apply, inner_smul_right, hz, hz, inner_smul_right]; ring }
  refine ⟨L.mkContinuous (∏ y ∈ (insert x F).erase x, ‖f.1 y‖) fun u => ?_, fun u => rfl⟩
  show ‖τ (put f x u)‖ ≤ _
  rw [t.norm (put_off (Finset.mem_insert_self x F) fun y hy => hF y fun h => hy (Finset.mem_insert_of_mem h)), ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self x F), show (put f x u).1 x = u from Function.update_self _ _ _, mul_comm]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun y hy => ?_) (norm_nonneg _)
  rw [show (put f x u).1 y = f.1 y from Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _]

/-! ### The states on which the energy is defined -/

/-- At each place the energy of this place is defined. -/
def Smooth (V : X → ℝ → K →ₗᵢ[ℂ] K) (f : Fam e) : Prop := ∀ x, f.1 x ∈ Dom (V x)

/-- The finite sums of products of such states. -/
def Sums (V : X → ℝ → K →ₗᵢ[ℂ] K) (τ : Fam e → J) : Submodule ℂ J := Submodule.span ℂ (τ '' {f | Smooth V f})

/-- The states that no clock changes. -/
def Same (U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J) : Submodule ℂ J where
  carrier := {y | ∀ a, U a y = y}
  zero_mem' _ := map_zero _
  add_mem' h k a := by rw [map_add, h a, k a]
  smul_mem' c y h a := by rw [map_smul, h a]

/-- The states used: sums of products of states with an energy, and what no clock changes. -/
def Stage (V : X → ℝ → K →ₗᵢ[ℂ] K) (τ : Fam e → J) (U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J) : Submodule ℂ J := Sums V τ ⊔ Same U

omit [DecidableEq X] in
theorem moved {W : ℝ → K →ₗᵢ[ℂ] K} (m : Motion W) (t : ℝ) {u : K} (h : u ∈ Dom W) : W t u ∈ Dom W := by
  have := ((W t).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) (mem_dom.mp h)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show W s (W t u) = W t (W s u)
  rw [← m.add, add_comm, m.add]

theorem step_smooth (m : ∀ x, Motion (V x)) (a : X →₀ ℝ) {f : Fam e} (h : Smooth V f) : Smooth V (step m a f) := fun x => moved (m x) _ (h x)

/-- On a product of states with an energy, the energy is defined for clocks that run at any rates. -/
theorem runs (t : Product e τ) (m : ∀ x, Motion (V x)) (p : Places U) (hU : ∀ a f, U a (τ f) = τ (step m a f)) {f : Fam e} (h : Smooth V f) (N : X →₀ ℝ) : τ f ∈ Dom (along U N) := by
  induction N using Finsupp.induction_linear with
  | zero =>
    refine (differentiableAt_const (τ f)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show U (t • 0) (τ f) = τ f
    rw [smul_zero, p.none]
  | add N M hN hM =>
    have := Eachplace.together (p.motion N).none (p.motion N).cont (DifferentiableAt.hasDerivAt hN) (DifferentiableAt.hasDerivAt hM) ((p.motion M).none _)
    refine this.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show U (t • (N + M)) (τ f) = U (t • N) (U (t • M) (τ f))
    rw [smul_add, p.add]
  | single x r =>
    obtain ⟨A, hA⟩ := slot t f x
    have d : DifferentiableAt ℝ (fun s : ℝ => V x (s * r) (f.1 x)) 0 := by
      have h1 : DifferentiableAt ℝ (fun s => V x s (f.1 x)) (0 * r) := by rw [zero_mul]; exact h x
      exact DifferentiableAt.comp (0 : ℝ) (g := fun s => V x s (f.1 x)) (f := fun s : ℝ => s * r) h1 (differentiableAt_id.mul_const r)
    refine ((A.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) d).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show U (s • Finsupp.single x r) (τ f) = A (V x (s * r) (f.1 x))
    rw [hU, hA]
    refine congrArg τ (Subtype.ext (funext fun y => ?_))
    show V y ((s • Finsupp.single x r) y) (f.1 y) = Function.update f.1 x _ y
    by_cases c : y = x
    · subst c; simp
    · rw [Function.update_of_ne c, Finsupp.smul_apply, Finsupp.single_eq_of_ne c, smul_zero, (m y).none]

theorem stage_dom (t : Product e τ) (m : ∀ x, Motion (V x)) (p : Places U) (hU : ∀ a f, U a (τ f) = τ (step m a f)) (N : X →₀ ℝ) : Stage V τ U ≤ Dom (along U N) := by
  refine sup_le (Submodule.span_le.mpr ?_) fun y hy => (differentiableAt_const y).congr_of_eventuallyEq (Eventually.of_forall fun s => hy _)
  rintro _ ⟨f, hf, rfl⟩
  exact runs t m p hU hf N

theorem sums_keep (m : ∀ x, Motion (V x)) (hU : ∀ a f, U a (τ f) = τ (step m a f)) (a : X →₀ ℝ) {y : J} (h : y ∈ Sums V τ) : U a y ∈ Sums V τ := by
  refine Submodule.span_induction (p := fun y _ => U a y ∈ Sums V τ) ?_ (by show U a 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _) (fun y z _ _ ha hb => by show U a (y + z) ∈ _; rw [map_add]; exact Submodule.add_mem _ ha hb) (fun c y _ ha => by show U a (c • y) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c ha) h
  rintro _ ⟨f, hf, rfl⟩
  rw [hU]; exact Submodule.subset_span ⟨_, step_smooth m a hf, rfl⟩

theorem stage_keep (m : ∀ x, Motion (V x)) (hU : ∀ a f, U a (τ f) = τ (step m a f)) (a : X →₀ ℝ) {y : J} (h : y ∈ Stage V τ U) : U a y ∈ Stage V τ U := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add, hv a]
  exact Submodule.add_mem_sup (sums_keep m hU a hu) hv

/-- **These states come close to every state.** -/
theorem sums_dense [CompleteSpace K] (t : Product e τ) (m : ∀ x, Motion (V x)) (he : ∀ x, e x ∈ Dom (V x)) : Dense (Sums V τ : Set J) := by
  refine fun y => closure_minimal (s := (Submodule.span ℂ (Set.range τ) : Set J)) ?_ isClosed_closure (t.all y)
  rw [← Submodule.topologicalClosure_coe]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨F, hF⟩ := f.2
  let c : (X → K) → Fam e := fun g => ⟨fun x => if x ∈ F then g x else e x, F, fun x hx => if_neg hx⟩
  have cc : Continuous fun g => τ (c g) := t.cont F (fun g x hx => if_neg hx) fun x => by
    show Continuous fun g : X → K => if x ∈ F then g x else e x
    split_ifs
    · exact continuous_apply x
    · exact continuous_const
  have cf : c f.1 = f := Subtype.ext (funext fun x => by
    show (if x ∈ F then f.1 x else e x) = f.1 x
    split_ifs with h
    · rfl
    · exact (hF x h).symm)
  have d : Dense (Set.pi Set.univ fun x => (Dom (V x) : Set K)) := dense_pi _ fun x _ y => by
    have := (m x).all y
    rwa [show Set.range (ins (V x)) = (Dom (V x) : Set K) from Subtype.range_coe] at this
  show τ f ∈ closure (Sums V τ : Set J)
  rw [← cf]
  refine map_mem_closure (f := fun g => τ (c g)) cc (d f.1) fun g hg => Submodule.subset_span ⟨c g, fun x => ?_, rfl⟩
  show (if x ∈ F then g x else e x) ∈ _
  split_ifs
  · exact hg x trivial
  · exact he x

theorem stage_dense [CompleteSpace K] (t : Product e τ) (m : ∀ x, Motion (V x)) (he : ∀ x, e x ∈ Dom (V x)) : DenseRange (Stage V τ U).subtypeₗᵢ := fun y => by
  rw [show Set.range (Stage V τ U).subtypeₗᵢ = (Stage V τ U : Set J) from Subtype.range_coe]
  exact closure_mono (fun _ h => Submodule.mem_sup_left h) (sums_dense t m he y)

/-! ### One state that obeys all constraints -/

omit [DecidableEq X] in
/-- On finitely many states, whatever is linear is the product with one state. -/
theorem riesz (L : K →ₗ[ℂ] ℂ) (S : Finset K) : ∃ g : K, ∀ v ∈ S, ⟪g, v⟫_ℂ = L v := by
  let W : Submodule ℂ K := Submodule.span ℂ (S : Set K)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_finset ℂ S
  haveI : CompleteSpace W := FiniteDimensional.complete ℂ W
  let l : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (L ∘ₗ W.subtype)
  refine ⟨((InnerProductSpace.toDual ℂ W).symm l : W), fun v hv => ?_⟩
  exact (InnerProductSpace.toDual_symm_apply (x := (⟨v, Submodule.subset_span hv⟩ : W)) (y := l))

omit [DecidableEq X] [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
theorem finite_prod {L : X → K → ℂ} (Le : ∀ x, L x (e x) = 1) {F : Finset X} {f : Fam e} (h : ∀ x, x ∉ F → f.1 x = e x) : ∏ᶠ x, L x (f.1 x) = ∏ x ∈ F, L x (f.1 x) :=
  finprod_eq_prod_of_mulSupport_subset _ fun x hx => by
    by_contra q
    exact hx (by show L x (f.1 x) = 1; rw [h x q, Le])

omit [DecidableEq X] in
/-- **The product of the states of the places.** Let `L x` say something about the state of each place `x`, and let it say `1` about `e x`. Then there is something said about the universe that is the product of these. -/
theorem exists_product (t : Product e τ) (L : X → K →ₗ[ℂ] ℂ) (Le : ∀ x, L x (e x) = 1) : ∃ M : J →ₗ[ℂ] ℂ, ∀ f, M (τ f) = ∏ᶠ x, L x (f.1 x) := by
  classical
  let a : (Fam e →₀ ℂ) →ₗ[ℂ] J := Finsupp.linearCombination ℂ τ
  let b : (Fam e →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun f => ∏ᶠ x, L x (f.1 x)
  have ker : ∀ c, a c = 0 → b c = 0 := fun c h => by
    choose F hF using fun f : Fam e => f.2
    let G : Finset X := c.support.biUnion F
    have off : ∀ f ∈ c.support, ∀ x, x ∉ G → f.1 x = e x := fun f hf x hx => hF f x fun q => hx (Finset.mem_biUnion.mpr ⟨f, hf, q⟩)
    choose g hg using fun x => riesz (L x) (c.support.image fun f => f.1 x)
    let g' : Fam e := ⟨fun x => if x ∈ G then g x else e x, G, fun x hx => if_neg hx⟩
    have q : ∀ f ∈ c.support, ∏ᶠ x, L x (f.1 x) = ⟪τ g', τ f⟫_ℂ := fun f hf => by
      rw [finite_prod (L := fun x => L x) Le (off f hf), t.inner G g' f (fun x hx => if_neg hx) (off f hf)]
      refine Finset.prod_congr rfl fun x hx => ?_
      show _ = ⟪(if x ∈ G then g x else e x), f.1 x⟫_ℂ
      rw [if_pos hx]
      exact (hg x _ (Finset.mem_image_of_mem _ hf)).symm
    show Finsupp.linearCombination ℂ _ c = 0
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_congr rfl fun f hf => by rw [q f hf]]
    have : ⟪τ g', a c⟫_ℂ = 0 := by rw [h, inner_zero_right]
    rw [← this]
    show _ = ⟪τ g', Finsupp.linearCombination ℂ τ c⟫_ℂ
    rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [inner_smul_right, smul_eq_mul]
  obtain ⟨s, hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨M, hM⟩ := LinearMap.exists_extend (b ∘ₗ s)
  refine ⟨M, fun f => ?_⟩
  have e1 : a (Finsupp.single f 1) = τ f := by show Finsupp.linearCombination ℂ τ _ = _; rw [Finsupp.linearCombination_single, one_smul]
  have e2 : b (Finsupp.single f 1) = ∏ᶠ x, L x (f.1 x) := by show Finsupp.linearCombination ℂ _ _ = _; rw [Finsupp.linearCombination_single, one_smul]
  let z : LinearMap.range a := ⟨τ f, _, e1⟩
  have h1 : M (τ f) = b (s z) := LinearMap.congr_fun hM z
  have h2 : a (s z) = τ f := congrArg Subtype.val (LinearMap.congr_fun hs z)
  rw [h1, ← e2, ← sub_eq_zero, ← map_sub]
  exact ker _ (by rw [map_sub, h2, e1, sub_self])

/-- **The given states of the places.** Each has the length one and an energy, and there is something that never changes at its place and says `1` about it. -/
structure Ready (V : X → ℝ → K →ₗᵢ[ℂ] K) (e : X → K) : Prop where
  unit : ∀ x, ‖e x‖ = 1
  dom : ∀ x, e x ∈ Dom (V x)
  say : ∀ x, ∃ L : K →ₗ[ℂ] ℂ, L (e x) = 1 ∧ ∀ s, ∀ u ∈ Dom (V x), L (V x s u) = L u

omit [DecidableEq X] in
/-- There are such states, and they can be the same at places with the same motion. -/
theorem exists_ready [CompleteSpace K] (w : ∀ x, Runs (V x)) : ∃ e : X → K, Ready V e ∧ ∀ x y, V x = V y → e x = e y := by
  have ch : ∀ W : ℝ → K →ₗᵢ[ℂ] K, ∃ k : K, Runs W → ‖k‖ = 1 ∧ k ∈ Dom W ∧ ∃ L : K →ₗ[ℂ] ℂ, L k = 1 ∧ ∀ s, ∀ u ∈ Dom W, L (W s u) = L u := fun W => by
    by_cases q : Runs W
    · obtain ⟨φ, φ0, still⟩ := unchanging q.motion.none q.motion.add q.motion.cont q.null
      obtain ⟨d, hd⟩ : ∃ d, φ d ≠ 0 := by
        by_contra c; push_neg at c; exact φ0 (LinearMap.ext c)
      obtain ⟨L, hL⟩ := LinearMap.exists_extend φ
      have hL' : ∀ d : Dom W, L d = φ d := fun d => LinearMap.congr_fun hL d
      have d0 : ‖(d : K)‖ ≠ 0 := fun z => hd (by rw [show d = 0 from Subtype.ext (norm_eq_zero.mp z), map_zero])
      let c : ℂ := ((‖(d : K)‖⁻¹ : ℝ) : ℂ)
      have c0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero d0)
      refine ⟨c • (d : K), fun _ => ⟨?_, (Dom W).smul_mem _ d.2, (c * φ d)⁻¹ • L, ?_, fun s u hu => ?_⟩⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ d0]
      · rw [LinearMap.smul_apply, map_smul, hL', smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero c0 hd)]
      · rw [LinearMap.smul_apply, LinearMap.smul_apply]
        congr 1
        have := still s ⟨u, hu⟩
        rw [← hL', ← hL'] at this
        exact this
    · exact ⟨0, fun h => absurd h q⟩
  choose k hk using ch
  exact ⟨fun x => k (V x), ⟨fun x => (hk _ (w x)).1, fun x => (hk _ (w x)).2.1, fun x => (hk _ (w x)).2.2⟩, fun x y h => congrArg k h⟩

/-- **`ψ` obeys the constraint of every place.** -/
structure Obeys (V : X → ℝ → K →ₗᵢ[ℂ] K) (τ : Fam e → J) (U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J) (ψ : Stage V τ U →ₗ[ℂ] ℂ) : Prop where
  some : ψ ≠ 0
  still : ∀ a (y y' : Stage V τ U), (y' : J) = U a y → ψ y' = ψ y

section names
variable {G : Type*} [Group G] [MulAction G X]

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
/-- What is at the place `x` is moved to the place `g • x`. -/
def carry (g : G) (es : ∀ (g : G) x, e (g • x) = e x) (f : Fam e) : Fam e := ⟨fun x => f.1 (g⁻¹ • x), by
  obtain ⟨F, hF⟩ := f.2
  refine ⟨F.image (g • ·), fun x hx => ?_⟩
  show f.1 (g⁻¹ • x) = e x
  rw [hF (g⁻¹ • x) fun h => hx (Finset.mem_image.mpr ⟨_, h, smul_inv_smul g x⟩), es]⟩

/-- **New names for the places.** If places with the same motion are exchanged, the clocks go along. The group may be infinite, such as the shifts of a lattice. -/
theorem exists_names [CompleteSpace J] (t : Product e τ) (m : ∀ x, Motion (V x)) (hU : ∀ a f, U a (τ f) = τ (step m a f)) (same : ∀ (g : G) x, V (g • x) = V x) (es : ∀ (g : G) x, e (g • x) = e x) :
    ∃ P : G → J →ₗᵢ[ℂ] J, (∀ g f, P g (τ f) = τ (carry g es f)) ∧ (∀ g h y, P (g * h) y = P g (P h y)) ∧ ∀ g a y, P g (U a y) = U (a.mapDomain (g • ·)) (P g y) := by
  choose P hP using fun g : G => lift t.all (F := carry g es) (fun f => ⟨carry g⁻¹ es f, Subtype.ext (funext fun x => by show f.1 (g⁻¹⁻¹ • g⁻¹ • x) = f.1 x; rw [inv_inv, smul_inv_smul])⟩) fun f h => by
    obtain ⟨F, hf, hh⟩ := two f h
    have off : ∀ {f : Fam e}, (∀ x, x ∉ F → f.1 x = e x) → ∀ x, x ∉ F.image (g • ·) → (carry g es f).1 x = e x := fun {f} hf x hx => by
      show f.1 (g⁻¹ • x) = e x
      rw [hf (g⁻¹ • x) fun h => hx (Finset.mem_image.mpr ⟨_, h, smul_inv_smul g x⟩), es]
    rw [t.inner F f h hf hh, t.inner _ _ _ (off hf) (off hh), Finset.prod_image fun x _ y _ h => (MulAction.injective g) h]
    refine Finset.prod_congr rfl fun x _ => ?_
    show ⟪f.1 (g⁻¹ • g • x), h.1 (g⁻¹ • g • x)⟫_ℂ = _
    rw [inv_smul_smul]
  refine ⟨P, hP, fun g h y => ?_, fun g a y => ?_⟩
  · refine every t.all (A := (P (g * h)).toContinuousLinearMap) (B := (P g).toContinuousLinearMap ∘L (P h).toContinuousLinearMap) (fun f => ?_) y
    show P (g * h) (τ f) = P g (P h (τ f))
    rw [hP, hP, hP]; exact congrArg τ (Subtype.ext (funext fun x => by show f.1 ((g * h)⁻¹ • x) = f.1 (h⁻¹ • g⁻¹ • x); rw [mul_inv_rev, mul_smul]))
  · refine every t.all (A := (P g).toContinuousLinearMap ∘L (U a).toContinuousLinearMap) (B := (U (a.mapDomain (g • ·))).toContinuousLinearMap ∘L (P g).toContinuousLinearMap) (fun f => ?_) y
    show P g (U a (τ f)) = U _ (P g (τ f))
    rw [hU, hP, hP, hU]
    refine congrArg τ (Subtype.ext (funext fun x => ?_))
    show V (g⁻¹ • x) (a (g⁻¹ • x)) (f.1 (g⁻¹ • x)) = V x (a.mapDomain (g • ·) x) (f.1 (g⁻¹ • x))
    have q : a.mapDomain (g • ·) x = a (g⁻¹ • x) := by
      have := Finsupp.mapDomain_apply (MulAction.injective g) a (g⁻¹ • x)
      rwa [smul_inv_smul] at this
    rw [q, ← same g (g⁻¹ • x), smul_inv_smul]

/-- **One state obeys the constraints of infinitely many places.** It is a product of states of the single places. On the sums of products it does not depend on the names of the places. -/
theorem exists_state (t : Product e τ) (m : ∀ x, Motion (V x)) (r : Ready V e) (hU : ∀ a f, U a (τ f) = τ (step m a f)) (same : ∀ (g : G) x, V (g • x) = V x) (es : ∀ (g : G) x, e (g • x) = e x) {P : G → J →ₗᵢ[ℂ] J} (hP : ∀ g f, P g (τ f) = τ (carry g es f)) :
    ∃ ψ, Obeys V τ U ψ ∧ ∀ g (y y' : Stage V τ U), (y : J) ∈ Sums V τ → (y' : J) = P g y → ψ y' = ψ y := by
  have ch : ∀ (W : ℝ → K →ₗᵢ[ℂ] K) (k : K), ∃ L : K →ₗ[ℂ] ℂ, (∃ x, V x = W ∧ e x = k) → L k = 1 ∧ ∀ s, ∀ u ∈ Dom W, L (W s u) = L u := fun W k => by
    by_cases q : ∃ x, V x = W ∧ e x = k
    · obtain ⟨x, rfl, rfl⟩ := q
      obtain ⟨L, h⟩ := r.say x
      exact ⟨L, fun _ => h⟩
    · exact ⟨0, fun h => absurd h q⟩
  choose l hl using ch
  let L : X → K →ₗ[ℂ] ℂ := fun x => l (V x) (e x)
  have Le : ∀ x, L x (e x) = 1 := fun x => (hl _ _ ⟨x, rfl, rfl⟩).1
  obtain ⟨M, hM⟩ := exists_product t L Le
  have one : ∀ a, ∀ y ∈ Sums V τ, M (U a y) = M y := fun a y h => by
    refine Submodule.span_induction (p := fun y _ => M (U a y) = M y) ?_ (by show M (U a 0) = M 0; rw [map_zero]) (fun y z _ _ ha hb => by show M (U a (y + z)) = M (y + z); rw [map_add, map_add, map_add, ha, hb]) (fun c y _ ha => by show M (U a (c • y)) = M (c • y); rw [map_smul, map_smul, map_smul, ha]) h
    rintro _ ⟨f, hf, rfl⟩
    rw [hU, hM, hM]
    exact finprod_congr fun x => (hl _ _ ⟨x, rfl, rfl⟩).2 _ _ (hf x)
  have two : ∀ g, ∀ y ∈ Sums V τ, M (P g y) = M y := fun g y h => by
    refine Submodule.span_induction (p := fun y _ => M (P g y) = M y) ?_ (by show M (P g 0) = M 0; rw [map_zero]) (fun y z _ _ ha hb => by show M (P g (y + z)) = M (y + z); rw [map_add, map_add, map_add, ha, hb]) (fun c y _ ha => by show M (P g (c • y)) = M (c • y); rw [map_smul, map_smul, map_smul, ha]) h
    rintro _ ⟨f, -, rfl⟩
    rw [hP, hM, hM, ← finprod_comp_equiv (MulAction.toPerm g)]
    refine finprod_congr fun x => ?_
    show l (V (g • x)) (e (g • x)) (f.1 (g⁻¹ • g • x)) = l (V x) (e x) (f.1 x)
    rw [same, es, inv_smul_smul]
  refine ⟨M ∘ₗ (Stage V τ U).subtype, ⟨fun z => ?_, fun a y y' h => ?_⟩, fun g y y' hy h => ?_⟩
  · let f : Fam e := ⟨e, ∅, fun _ _ => rfl⟩
    have h : τ f ∈ Stage V τ U := Submodule.mem_sup_left (Submodule.subset_span ⟨f, r.dom, rfl⟩)
    have : M (τ f) = 0 := LinearMap.congr_fun z ⟨_, h⟩
    rw [hM, finprod_eq_one_of_forall_eq_one fun x => Le x] at this
    exact one_ne_zero this
  · show M y' = M y
    obtain ⟨u, hu, v, hv, q⟩ := Submodule.mem_sup.mp y.2
    rw [h, ← q, map_add, map_add, map_add, one a u hu, hv a]
  · show M y' = M y
    rw [h]; exact two g y hy

end names

/-! ### Time -/

/-- The energy for clocks that run at the rates `N`. -/
noncomputable def energy (t : Product e τ) (m : ∀ x, Motion (V x)) (p : Places U) (hU : ∀ a f, U a (τ f) = τ (step m a f)) (N : X →₀ ℝ) : Stage V τ U →ₗ[ℂ] J := gen (along U N) ∘ₗ Submodule.inclusion (stage_dom t m p hU N)

/-- **For clocks that run at any rates this is a universe.** -/
theorem world (t : Product e τ) (m : ∀ x, Motion (V x)) (p : Places U) (hU : ∀ a f, U a (τ f) = τ (step m a f)) {ψ : Stage V τ U →ₗ[ℂ] ℂ} (o : Obeys V τ U ψ) (N : X →₀ ℝ) :
    World (along U N) (Stage V τ U).subtypeₗᵢ (fun s y => ⟨U (s • N) y, stage_keep m hU _ y.2⟩) (energy t m p hU N) ψ where
  none := (p.motion N).none
  add := (p.motion N).add
  cont := (p.motion N).cont
  energy d := hasDerivAt_gen (⟨d, stage_dom t m p hU N d.2⟩ : Dom (along U N))
  stays _ _ := rfl
  still s d := o.still (s • N) d _ rfl

omit [DecidableEq X] in
/-- A state of finite length that obeys all constraints is one of the states on which the energies are defined. -/
theorem fine [CompleteSpace J] (p : Places U) (keep : ∀ a, ∀ y ∈ Stage V τ U, U a y ∈ Stage V τ U) (all : DenseRange (Stage V τ U).subtypeₗᵢ) {ψ : Stage V τ U →ₗ[ℂ] ℂ} (o : Obeys V τ U ψ) : Decided.State ψ := by
  by_cases c : Continuous ψ
  · right
    obtain ⟨Ψ, h⟩ := named all c
    have fix : ∀ a, U a Ψ = Ψ := fun a => by
      refine ext_inner_right ℂ fun y => all.induction_on (p := fun y => ⟪U a Ψ, y⟫_ℂ = ⟪Ψ, y⟫_ℂ) y (isClosed_eq (by fun_prop) (by fun_prop)) fun d => ?_
      let d' : Stage V τ U := ⟨U (-a) d, keep _ _ d.2⟩
      have q : (d : J) = U a d' := by
        show (d : J) = U a (U (-a) d)
        rw [← p.add, add_neg_cancel, p.none]
      show ⟪U a Ψ, (d : J)⟫_ℂ = _
      rw [q, (U a).inner_map_map]
      exact (h d').trans ((o.still (-a) d d' rfl).trans (h d).symm)
    refine ⟨⟨Ψ, Submodule.mem_sup_right fix⟩, fun z => o.some (LinearMap.ext fun d => ?_), LinearMap.ext fun d => (h d).symm⟩
    have : Ψ = 0 := congrArg Subtype.val z
    rw [← h, this, inner_zero_left]; rfl
  · exact Or.inl c

/-- **Whichever clocks run, some state never comes back.** -/
theorem away (t : Product e τ) (m : ∀ x, Motion (V x)) (he : ∀ x, e x ∈ Dom (V x)) (far : ∀ x, ∃ k : Dom (V x), Away (V x) (ins (V x)) k) (hU : ∀ a f, U a (τ f) = τ (step m a f)) {N : X →₀ ℝ} (N0 : N ≠ 0) : ∃ d : Stage V τ U, Away (along U N) (Stage V τ U).subtypeₗᵢ d := by
  obtain ⟨x₀, hx⟩ : ∃ x, N x ≠ 0 := by
    by_contra q; push_neg at q; exact N0 (Finsupp.ext q)
  -- A state of this place with the length one, which never comes back.
  obtain ⟨k, k1, kd, away⟩ : ∃ k : K, ‖k‖ = 1 ∧ k ∈ Dom (V x₀) ∧ ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → ¬Tendsto (fun n => V x₀ (s n) k) atTop (𝓝 k) := by
    obtain ⟨k, hk⟩ := far x₀
    have k0 : ‖(k : K)‖ ≠ 0 := fun z => by
      refine hk (fun n => n) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) ?_
      show Tendsto (fun n : ℕ => V x₀ n (k : K)) atTop (𝓝 (k : K))
      rw [norm_eq_zero.mp z]; simp only [map_zero]; exact tendsto_const_nhds
    refine ⟨((‖(k : K)‖⁻¹ : ℝ) : ℂ) • (k : K), ?_, (Dom (V x₀)).smul_mem _ k.2, fun s hs lim => hk s hs ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ k0]
    · have := lim.const_smul ((‖(k : K)‖ : ℝ) : ℂ)
      simp only [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ k0, Complex.ofReal_one, one_smul] at this
      exact this
  -- All other places are in the given states.
  let f : Fam e := put ⟨e, ∅, fun _ _ => rfl⟩ x₀ k
  have fx : f.1 x₀ = k := Function.update_self _ _ _
  have fy : ∀ y, y ≠ x₀ → f.1 y = e y := fun y h => Function.update_of_ne h _ _
  have f1 : ∀ y, ‖f.1 y‖ = 1 := fun y => by
    by_cases h : y = x₀
    · rw [h, fx, k1]
    · rw [fy y h, t.unit]
  have fs : Smooth V f := fun y => by
    by_cases h : y = x₀
    · subst h; rw [fx]; exact kd
    · rw [fy y h]; exact he y
  let F : Finset X := insert x₀ N.support
  have off : ∀ y, y ∉ F → f.1 y = e y := fun y hy => fy y fun h => hy (h ▸ Finset.mem_insert_self _ _)
  have off' : ∀ s : ℝ, ∀ y, y ∉ F → (step m (s • N) f).1 y = e y := fun s y hy => step_off m _ (F := F) off y fun h => (Finset.mem_union.mp h).elim hy fun h => hy (Finset.mem_insert_of_mem (Finsupp.support_smul h))
  refine ⟨⟨τ f, Submodule.mem_sup_left (Submodule.subset_span ⟨f, fs, rfl⟩)⟩, fun s hs lim => ?_⟩
  have lim : Tendsto (fun n => U (s n • N) (τ f)) atTop (𝓝 (τ f)) := lim
  have n1 : ‖τ f‖ = 1 := by rw [t.norm off, Finset.prod_congr rfl fun x _ => f1 x, Finset.prod_const_one]
  -- If the universe comes back, then the place `x₀` comes back up to a number.
  have p : Tendsto (fun n => ‖⟪τ f, U (s n • N) (τ f)⟫_ℂ‖) atTop (𝓝 1) := by
    have := ((innerSL ℂ (τ f)).continuous.tendsto (τ f)).comp lim
    have := this.norm
    simp only [innerSL_apply, inner_self_eq_norm_sq_to_K, n1] at this
    simpa using this
  have q : ∀ n, ‖⟪τ f, U (s n • N) (τ f)⟫_ℂ‖ ≤ ‖⟪k, V x₀ (s n * N x₀) k⟫_ℂ‖ := fun n => by
    rw [hU, t.inner F _ _ off (off' _), norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self x₀ _)]
    have h0 : ⟪f.1 x₀, (step m (s n • N) f).1 x₀⟫_ℂ = ⟪k, V x₀ (s n * N x₀) k⟫_ℂ := by
      show ⟪f.1 x₀, V x₀ (s n * N x₀) (f.1 x₀)⟫_ℂ = _
      rw [fx]
    rw [h0]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun y _ => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    show ‖f.1 y‖ * ‖V y _ (f.1 y)‖ ≤ 1
    rw [(V y _).norm_map, f1, one_mul]
  have b : ∀ n, ‖⟪k, V x₀ (s n * N x₀) k⟫_ℂ‖ ≤ 1 := fun n => (norm_inner_le_norm _ _).trans (by rw [(V x₀ _).norm_map, k1, one_mul])
  obtain ⟨s', hs', back⟩ := returns (m x₀) k1 (s := fun n => s n * N x₀) (by simp only [abs_mul]; exact hs.atTop_mul_const (abs_pos.mpr hx)) (tendsto_of_tendsto_of_tendsto_of_le_of_le p tendsto_const_nhds q b)
  exact away s' hs' back

/-- What the theorems say about infinitely many places that do not act on each other. `U` are the clocks of the places, and `P` exchanges places with the same motion.
    There is a state `ψ` that obeys the constraint of every single place, and which on the sums of products does not depend on the names of the places. In every state that obeys all constraints almost all questions tell time and law, for ever, when the clocks of any finite number of places run, at any rates. This holds for any finite number of choices of these places and rates at once, and for each choice any two questions share one time. -/
def Everywhen {e : X → K} (τ : Fam e → J) (V : X → ℝ → K →ₗᵢ[ℂ] K) (G : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ (U : (X →₀ ℝ) → J →ₗᵢ[ℂ] J) (P : G → J →ₗᵢ[ℂ] J), Places U ∧ (∀ a (f f' : Fam e), (∀ x, f'.1 x = V x (a x) (f.1 x)) → U a (τ f) = τ f') ∧ (∀ g (f f' : Fam e), (∀ x, f'.1 (g • x) = f.1 x) → P g (τ f) = τ f') ∧ (∀ g a y, P g (U a y) = U (a.mapDomain (g • ·)) (P g y)) ∧
    (∃ ψ, Obeys V τ U ψ ∧ ∀ g (y y' : Stage V τ U), (y : J) ∈ Sums V τ → (y' : J) = P g y → ψ y' = ψ y) ∧
    ∀ ψ, Obeys V τ U ψ → ∀ (B : Type) [Fintype B] (N : B → X →₀ ℝ), (∀ b, N b ≠ 0) → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → Stage V τ U | ∀ b, (∀ s, Tells (along U (N b)) (Stage V τ U).subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (along U (N b)) (Stage V τ U).subtypeₗᵢ (q s) (q s')}

/-- **The constraints of infinitely many places, and time at every place.** -/
theorem emerges [CompleteSpace K] [CompleteSpace J] (t : Product e τ) (w : ∀ x, Runs (V x)) (r : Ready V e) {G : Type*} [Group G] [MulAction G X] (same : ∀ (g : G) x, V (g • x) = V x) (es : ∀ (g : G) x, e (g • x) = e x) : Everywhen τ V G := by
  have m := fun x => (w x).motion
  obtain ⟨U, p, hU⟩ := exists_places t m
  obtain ⟨P, hP, -, c⟩ := exists_names t m hU same es
  refine ⟨U, P, p, fun a f f' h => ?_, fun g f f' h => ?_, c, exists_state t m r hU same es hP, fun ψ o B _ N hN S _ k => ?_⟩
  · rw [hU]; exact congrArg τ (Subtype.ext (funext fun x => (h x).symm))
  · rw [hP]; exact congrArg τ (Subtype.ext (funext fun x => by show f.1 (g⁻¹ • x) = f'.1 x; rw [← h, smul_inv_smul]))
  · exact Chance.several (fun b => world t m p hU o (N b)) (stage_dense t m r.dom) (fun _ => fine p (fun a _ h => stage_keep m hU a h) (stage_dense t m r.dom) o) (fun b => away t m r.dom (fun x => (w x).away) hU (hN b)) k

section universes
open Kasner Founded Curved Bianchi

/-- **A Mixmaster universe at each of infinitely many places.** Space is closed and curved at each place and expands there at different rates in different directions, with a field that acts on itself in any way `P x` that grows at most exponentially, and any cosmological constant. All of this may differ from place to place. The constraint has to hold at every single place. -/
theorem mixmaster [CompleteSpace K] {j : State (volume : Measure (Fin 4 → ℝ)) →ₗᵢ[ℂ] K} (dense : DenseRange j) (κ : X → ℝ) {P : X → ℝ → ℝ} (cP : ∀ x, Continuous (P x)) {C b : ℝ} (b0 : 0 ≤ b) (hP : ∀ x y, |P x y| ≤ C * Real.exp (b * |y|)) :
    let rule := fun x => rule ![-1, 1, 1, 1] fun q => κ x * nine q + Real.exp (6 * q 0) * P x (q 3)
    (∃ V : X → ℝ → K →ₗᵢ[ℂ] K, ∀ x, Energy j (rule x) (V x)) ∧
    ∀ V : X → ℝ → K →ₗᵢ[ℂ] K, (∀ x, Energy j (rule x) (V x)) →
      (∃ e : X → K, Ready V e ∧ ∀ x y, V x = V y → e x = e y) ∧
      ∀ e : X → K, Ready V e → ∀ (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] (τ : Fam e → J), Product e τ →
        ∀ (G : Type) [Group G] [MulAction G X], (∀ (g : G) x, V (g • x) = V x) → (∀ (g : G) x, e (g • x) = e x) → Everywhen τ V G := by
  have h : ∀ V : X → ℝ → K →ₗᵢ[ℂ] K, (∀ x, Energy j (rule ![-1, 1, 1, 1] fun q => κ x * nine q + Real.exp (6 * q 0) * P x (q 3)) (V x)) → ∀ x, Runs (V x) := fun V en x =>
    Separated.runs (by have := cP x; unfold nine; fun_prop) (fun i => by fin_cases i <;> norm_num) (back 0) (((nine_fades (κ x)).add (field_fades (a := 0) (f := 3) (by decide) b0 (hP x))).congr fun x => by push_cast; ring) (en x)
  refine ⟨?_, fun V en => ⟨exists_ready (h V en), fun e r J _ _ _ τ t G _ _ same es => emerges t (h V en) r same es⟩⟩
  choose V hV using fun x => (Bianchi.mixmaster dense (κ x) (cP x) b0 (hP x)).1
  exact ⟨V, hV⟩

end universes

#print axioms lift
#print axioms exists_places
#print axioms runs
#print axioms sums_dense
#print axioms exists_product
#print axioms exists_ready
#print axioms exists_names
#print axioms exists_state
#print axioms emerges
#print axioms mixmaster
end Everyplace
