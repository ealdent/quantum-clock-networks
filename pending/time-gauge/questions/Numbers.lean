import Ripples
import Mathlib.Analysis.Normed.Operator.Completeness

/- The numbers are enough. A state of a closed universe has to obey all constraints of general relativity. The states that come out of it by single questions need not obey them. What the theory says about the world are only the numbers `⟪x, A₁ A₂ … y⟫` for states `x`, `y` that obey the constraints and questions `A₁`, `A₂`, … asked one after the other. Here it is shown that nothing else is needed. If two systems of questions have the same numbers in the given states, and all other states come out of these by questions, then the two are the same up to names (`agree`). So the numbers fix which occasion is later (`later`), and the numbers have one account only (`only`). If a group moves the questions and leaves the given states as they are, it does not change the numbers (`turned`). For a free quantum field, or for gravitational waves with clocks made of the geometry, the numbers of one single state are enough, and it may be any state (`reach`, `enough`). -/
namespace Numbers
open Filter Topology Drawn
open scoped InnerProductSpace

variable {J J' : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup J'] [InnerProductSpace ℂ J'] {R Q ι : Type*}

/-- Questions asked one after the other. -/
def ask (E : R → Q → J →L[ℂ] J) (w : List (R × Q)) (x : J) : J := w.foldr (fun p y => E p.1 p.2 y) x

/-- **The same numbers**: in the given states `s`, all rows of questions have the same answers in both systems. -/
def Same (E : R → Q → J →L[ℂ] J) (s : ι → J) (E' : R → Q → J' →L[ℂ] J') (s' : ι → J') : Prop :=
  ∀ v w i j, ⟪ask E v (s i), ask E w (s j)⟫_ℂ = ⟪ask E' v (s' i), ask E' w (s' j)⟫_ℂ

/-- The questions lead from the given states to near every state. -/
def Reach (E : R → Q → J →L[ℂ] J) (s : ι → J) : Prop := Dense (Submodule.span ℂ (Set.range fun p : List (R × Q) × ι => ask E p.1 (s p.2)) : Set J)

variable {E : R → Q → J →L[ℂ] J} {s : ι → J} {E' : R → Q → J' →L[ℂ] J'} {s' : ι → J'}

/-- **The numbers fix the system of questions up to names.** -/
theorem agree [CompleteSpace J] [CompleteSpace J'] (h : Same E s E' s') (d : Reach E s) (d' : Reach E' s') :
    ∃ U : J ≃ₗᵢ[ℂ] J', (∀ i, U (s i) = s' i) ∧ ∀ r q x, U (E r q x) = E' r q (U x) := by
  let f := Finsupp.linearCombination ℂ fun p : List (R × Q) × ι => ask E p.1 (s p.2)
  let f' := Finsupp.linearCombination ℂ fun p : List (R × Q) × ι => ask E' p.1 (s' p.2)
  have len : ∀ a, ‖f a‖ = ‖f' a‖ := fun a => by
    have e : ⟪f a, f a⟫_ℂ = ⟪f' a, f' a⟫_ℂ := by
      simp only [f, f', Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum, h _ _ _ _]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e : ‖f a‖ ^ 2 = ‖f' a‖ ^ 2 := by exact_mod_cast e
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e
  have ker : LinearMap.ker f ≤ LinearMap.ker f' := fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    rw [← norm_eq_zero, ← len, ha, norm_zero]
  let g : LinearMap.range f →ₗ[ℂ] J' := (LinearMap.ker f).liftQ f' ker ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ a, g ⟨f a, a, rfl⟩ = f' a := fun a => by
    show (LinearMap.ker f).liftQ f' ker (f.quotKerEquivRange.symm ⟨f a, a, rfl⟩) = f' a
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have ng : ∀ y, ‖g y‖ = ‖y‖ := by
    rintro ⟨-, a, rfl⟩
    rw [hg, ← len]; rfl
  let G : LinearMap.range f →L[ℂ] J' := g.mkContinuous 1 fun y => by rw [ng, one_mul]
  have dr : (LinearMap.range f : Set J) = Submodule.span ℂ (Set.range fun p : List (R × Q) × ι => ask E p.1 (s p.2)) := by rw [Finsupp.range_linearCombination]
  have dr' : (LinearMap.range f' : Set J') = Submodule.span ℂ (Set.range fun p : List (R × Q) × ι => ask E' p.1 (s' p.2)) := by rw [Finsupp.range_linearCombination]
  have de : DenseRange (LinearMap.range f).subtypeL := by
    show Dense (Set.range Subtype.val)
    rw [Subtype.range_val]
    show Dense (LinearMap.range f : Set J)
    rw [dr]; exact d
  let U₀ : J →L[ℂ] J' := G.extend (LinearMap.range f).subtypeL de isUniformEmbedding_subtype_val.isUniformInducing
  have hU : ∀ a, U₀ (f a) = f' a := fun a => (G.extend_eq (LinearMap.range f).subtypeL de isUniformEmbedding_subtype_val.isUniformInducing ⟨f a, a, rfl⟩).trans (hg a)
  have nU : ∀ x, ‖U₀ x‖ = ‖x‖ := fun x => by
    refine de.induction_on (p := fun x => ‖U₀ x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨-, a, rfl⟩
    show ‖U₀ (f a)‖ = ‖f a‖
    rw [hU, len]
  let U₁ : J →ₗᵢ[ℂ] J' := ⟨U₀.toLinearMap, nU⟩
  have onto : Function.Surjective U₁ := fun y => by
    have cl : IsClosed (Set.range U₁) := U₁.isometry.isClosedEmbedding.isClosed_range
    have dn : Dense (Set.range U₁) := by
      refine Dense.mono ?_ (dr' ▸ d' : Dense (LinearMap.range f' : Set J'))
      rintro - ⟨a, rfl⟩
      exact ⟨f a, hU a⟩
    have := dn y
    rwa [cl.closure_eq] at this
  have at_word : ∀ w i, U₀ (ask E w (s i)) = ask E' w (s' i) := fun w i => by
    have := hU (Finsupp.single (w, i) 1)
    simpa only [f, f', Finsupp.linearCombination_single, one_smul] using this
  refine ⟨LinearIsometryEquiv.ofSurjective U₁ onto, fun i => at_word [] i, fun r q x => ?_⟩
  show U₀ (E r q x) = E' r q (U₀ x)
  have cl : IsClosed {x | U₀ (E r q x) = E' r q (U₀ x)} := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (fun y hy₀ => ?_) cl (d x)
  have hy : y ∈ Submodule.span ℂ (Set.range fun p : List (R × Q) × ι => ask E p.1 (s p.2)) := hy₀
  clear hy₀
  show U₀ (E r q y) = E' r q (U₀ y)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨w, i⟩, rfl⟩ := hy
    show U₀ (E r q (ask E w (s i))) = E' r q (U₀ (ask E w (s i)))
    rw [at_word]
    exact at_word ((r, q) :: w) i
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul c y _ hy => simp only [map_smul, hy]

/-- A change of names does not change which occasion is later. -/
theorem renamed (U : J ≃ₗᵢ[ℂ] J') (h : ∀ r q x, U (E r q x) = E' r q (U x)) {a b : R} (l : After E a b) : After E' a b := by
  obtain ⟨c, ca, cb, all⟩ := l
  refine ⟨c, ca, cb, fun t => ?_⟩
  obtain ⟨D, de, stay, di, low⟩ := all t
  refine ⟨U '' D, U.surjective.denseRange.dense_image U.continuous de, ?_, ?_, ?_⟩
  · rintro q _ ⟨x, hx, rfl⟩
    exact ⟨_, stay q x hx, h _ _ _⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ q
    simp only [← h, U.inner_map_map]
    exact di x hx y hy q
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := low x hx
    refine ⟨m, fun q => ?_⟩
    simp only [← h, U.inner_map_map]
    exact hm q

/-- **The numbers fix which occasion is later.** -/
theorem later [CompleteSpace J] [CompleteSpace J'] (h : Same E s E' s') (d : Reach E s) (d' : Reach E' s') (a b : R) : After E a b ↔ After E' a b := by
  obtain ⟨U, -, hU⟩ := agree h d d'
  refine ⟨renamed U hU, renamed U.symm fun r q x => ?_⟩
  exact U.injective (by rw [hU, U.apply_symm_apply, U.apply_symm_apply])

variable {M M' : Type*} [TopologicalSpace M] [PartialOrder M] [TopologicalSpace M'] [PartialOrder M'] {P : R → Set M} {P' : R → Set M'}

/-- **The numbers have one account only.** Let the spacetime `M` be an account of the one system of questions, and `M'` of the other one. If their numbers agree in the given states, `M` and `M'` are the same spacetime. -/
theorem only [CompleteSpace J] [CompleteSpace J'] (h : Same E s E' s') (d : Reach E s) (d' : Reach E' s') [T2Space M] [T2Space M'] (a : Account E P) (a' : Account E' P') (n : Layers.Nudges P) (n' : Layers.Nudges P') :
    ∃ θ : M ≃ₜ M', (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ r p, p ∈ P r ↔ θ p ∈ P' r :=
  emerges a ⟨a'.moments, fun r t => (later h d d' r t).trans (a'.order r t)⟩ n n'

/-- **What leaves the given states as they are cannot be seen.** `V` moves the states, and `ρ`, `κ` say how it moves the occasions and the questions. If the given states obey a constraint, so that `V` does not change them, then the numbers of the moved questions are the numbers of the questions. -/
theorem turned (V : J ≃ₗᵢ[ℂ] J) (ρ : R → R) (κ : Q → Q) (move : ∀ r q x, V (E r q x) = E (ρ r) (κ q) (V x)) (fix : ∀ i, V (s i) = s i) (v w : List (R × Q)) (i j : ι) :
    ⟪ask E (v.map (Prod.map ρ κ)) (s i), ask E (w.map (Prod.map ρ κ)) (s j)⟫_ℂ = ⟪ask E v (s i), ask E w (s j)⟫_ℂ := by
  have go : ∀ (v : List (R × Q)) i, ask E (v.map (Prod.map ρ κ)) (s i) = V (ask E v (s i)) := fun v i => by
    induction v with
    | nil => exact (fix i).symm
    | cons p v ih =>
      show E (ρ p.1) (κ p.2) (ask E (v.map (Prod.map ρ κ)) (s i)) = V (E p.1 p.2 (ask E v (s i)))
      rw [ih, move]
  rw [go, go, V.inner_map_map]

section one
open Ripples
variable {Y : Type*} [MetricSpace Y] {I : Set ℝ} {o : ℝ} {𝒮 : Set (Y → ℝ)} {K : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q] {ask' : Moment I o 𝒮 → Q ≃ₗ[ℝ] K} {W : K → J ≃ₗᵢ[ℂ] J}

/-- The waves mix all states. No closed part of the states is taken into itself by all of them, but for the part with nothing in it and the whole. For the states that come from the vacuum of a free field this is a known fact. -/
def Mixing (W : K → J ≃ₗᵢ[ℂ] J) : Prop := ∀ S : Submodule ℂ J, IsClosed (S : Set J) → (∀ h, ∀ x ∈ S, W h x ∈ S) → S = ⊥ ∨ S = ⊤

/-- **From any state the questions lead to near every other state.** -/
theorem reach [Nonempty (Moment I o 𝒮)] (mix : Mixing W) {x : J} (x0 : x ≠ 0) : Reach (field W ask') fun _ : Unit => x := by
  let S := Submodule.span ℂ (Set.range fun p : List (Moment I o 𝒮 × Q) × Unit => ask (field W ask') p.1 x)
  have stay : ∀ h, ∀ y ∈ S, W h y ∈ S := fun h y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨w, i⟩, rfl⟩ := hy
      let T : Moment I o 𝒮 := Classical.arbitrary _
      refine Submodule.subset_span ⟨((T, (ask' T).symm h) :: w, i), ?_⟩
      show W (ask' T ((ask' T).symm h)) (ask (field W ask') w x) = _
      rw [(ask' T).apply_symm_apply]
    | zero => rw [map_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact S.smul_mem c hy
  have hx : x ∈ S := Submodule.subset_span ⟨([], ()), rfl⟩
  rcases mix S.topologicalClosure S.isClosed_topologicalClosure fun h y hy => map_mem_closure (W h).continuous hy (stay h) with e | e
  · exact absurd ((Submodule.mem_bot ℂ).mp (e ▸ S.le_topologicalClosure hx)) x0
  · intro y
    have : y ∈ S.topologicalClosure := e ▸ Submodule.mem_top
    exact this

/-- **One state is enough, and it may be any state.** Let the world be in the state `x`. Let some system of questions `E'` with a state `x'` have the same numbers as the questions about the waves have in `x`, and let the questions lead from `x'` to near all of its states. Then an account of `E'` is an account of the questions about the waves. -/
theorem enough [Nonempty (Moment I o 𝒮)] [CompleteSpace J] [CompleteSpace J'] (mix : Mixing W) {x : J} (x0 : x ≠ 0) {E' : Moment I o 𝒮 → Q → J' →L[ℂ] J'} {x' : J'} (same : Same (field W ask') (fun _ : Unit => x) E' fun _ => x') (full : Reach E' fun _ : Unit => x')
    {P : Moment I o 𝒮 → Set M} (a : Account E' P) : Account (field W ask') P :=
  ⟨a.moments, fun r t => (later same (reach mix x0) full r t).trans (a.order r t)⟩

end one

#print axioms agree
#print axioms later
#print axioms only
#print axioms turned
#print axioms reach
#print axioms enough
end Numbers
