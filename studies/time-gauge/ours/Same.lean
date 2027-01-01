import OneTime
import Mathlib.Analysis.Normed.Operator.Completeness

/- **There is only one unchanging universe with given answers.** Two universes that do not change contain things with the same names. Suppose that every question inside has the same answer in both. Then the two are the same, as far as anything can be reached from the state with these things. So no choice is left when the universe is described without an outside time. -/
namespace Same
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']

section carry
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- What `X` reaches, with its limits. -/
def span (X : E →ₗ[ℂ] V) : Submodule ℂ V := (LinearMap.range X).topologicalClosure

omit [CompleteSpace V] in
theorem span_mem (X : E →ₗ[ℂ] V) (c : E) : X c ∈ span X := Submodule.le_topologicalClosure _ ⟨c, rfl⟩

def into (X : E →ₗ[ℂ] V) : E →ₗ[ℂ] span X := X.codRestrict _ (span_mem X)

omit [CompleteSpace V] in
theorem into_dense (X : E →ₗ[ℂ] V) : DenseRange (into X) := by
  rintro ⟨x, hx⟩
  rw [closure_subtype]
  have : x ∈ closure (Set.range X) := by simpa [span, ← SetLike.mem_coe] using hx
  convert this using 2
  ext y
  constructor
  · rintro ⟨-, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨into X c, ⟨c, rfl⟩, rfl⟩

instance (X : E →ₗ[ℂ] V) : CompleteSpace (span X) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace V] in
theorem carry (X : E →ₗ[ℂ] V) (Y : E →ₗ[ℂ] V') (h : ∀ c, ‖X c‖ = ‖Y c‖) : ∃ T : span X →L[ℂ] span Y, ∀ c, T (into X c) = into Y c := by
  letI : SeminormedAddCommGroup E := SeminormedAddCommGroup.induced E V X
  letI : NormedSpace ℂ E := NormedSpace.induced ℂ E V X
  have n : ∀ c : E, ‖into X c‖ = ‖c‖ := fun c => rfl
  let e : E →L[ℂ] span X := (into X).mkContinuous 1 fun c => by rw [one_mul, n]
  let f : E →L[ℂ] span Y := (into Y).mkContinuous 1 fun c => by rw [one_mul]; exact (h c).ge
  have i : IsUniformInducing e := (AddMonoidHomClass.isometry_of_norm e n).isUniformInducing
  exact ⟨f.extend e (into_dense X) i, fun c => f.extend_eq e (into_dense X) i c⟩

/-- Two families of states with the same inner products span the same space. -/
theorem match_ (X : E →ₗ[ℂ] V) (Y : E →ₗ[ℂ] V') (h : ∀ c, ‖X c‖ = ‖Y c‖) : ∃ T : span X ≃ₗᵢ[ℂ] span Y, ∀ c, T (into X c) = into Y c := by
  obtain ⟨T, hT⟩ := carry X Y h
  obtain ⟨S, hS⟩ := carry Y X fun c => (h c).symm
  have a : ∀ x, S (T x) = x := fun x => (into_dense X).induction_on (p := fun x => S (T x) = x) x (isClosed_eq (S.continuous.comp T.continuous) continuous_id) fun c => by beta_reduce; rw [hT, hS]
  have b : ∀ x, T (S x) = x := fun x => (into_dense Y).induction_on (p := fun x => T (S x) = x) x (isClosed_eq (T.continuous.comp S.continuous) continuous_id) fun c => by beta_reduce; rw [hS, hT]
  have k : ∀ x, ‖T x‖ = ‖x‖ := fun x => (into_dense X).induction_on (p := fun x => ‖T x‖ = ‖x‖) x (isClosed_eq T.continuous.norm continuous_norm) fun c => by beta_reduce; rw [hT]; exact (h c).symm
  exact ⟨{ toFun := T, invFun := S, map_add' := map_add T, map_smul' := map_smul T, left_inv := a, right_inv := b, norm_map' := k }, hT⟩
end carry

variable {J S : Type*}

/-- Something that can be done with one of the things: the thing `b j` itself, or its adjoint. -/
noncomputable def letter (b : J → V →L[ℂ] V) (p : J × Bool) : V →L[ℂ] V := if p.2 then adjoint (b p.1) else b p.1

/-- Several of them, one after the other. -/
noncomputable def word (b : J → V →L[ℂ] V) (w : List (J × Bool)) : V →L[ℂ] V := (w.map (letter b)).prod

/-- How a word turns, if the thing `j` turns by `χ j s` when the universe moves by `s`. -/
noncomputable def turned (χ : J → S → ℂ) (w : List (J × Bool)) (s : S) : ℂ := (w.map fun p => if p.2 then conj (χ p.1 s) else χ p.1 s).prod

/-- A question that can be asked inside: the movement of the universe makes no difference to it. -/
def Inner (χ : J → S → ℂ) (w : List (J × Bool)) : Prop := ∀ s, turned χ w s = 1

/-- A universe that does not change. The movement `go s` only multiplies its state by a number. The movement may have one parameter or many. The things `b j` turn by `χ j s`. -/
structure Unchanging (go : S → V ≃ₗᵢ[ℂ] V) (b : J → V →L[ℂ] V) (χ : J → S → ℂ) (p : S → ℂ) (Ψ : V) : Prop where
  one : ‖Ψ‖ = 1
  rest : ∀ s, go s Ψ = p s • Ψ
  turns : ∀ s j v, b j (go s v) = χ j s • go s (b j v)

variable {go : S → V ≃ₗᵢ[ℂ] V} {b : J → V →L[ℂ] V} {χ : J → S → ℂ} {p : S → ℂ} {Ψ : V}

theorem word_cons (b : J → V →L[ℂ] V) (q : J × Bool) (w : List (J × Bool)) (v : V) : word b (q :: w) v = letter b q (word b w v) := by
  rw [word, List.map_cons, List.prod_cons]
  rfl

theorem word_append (b : J → V →L[ℂ] V) (u w : List (J × Bool)) (v : V) : word b (u ++ w) v = word b u (word b w v) := by
  rw [word, List.map_append, List.prod_append]
  rfl

/-- The adjoint of a word is a word. -/
def back (w : List (J × Bool)) : List (J × Bool) := (w.map fun q => (q.1, !q.2)).reverse

theorem word_back (b : J → V →L[ℂ] V) (w : List (J × Bool)) (x y : V) : ⟪word b w x, y⟫_ℂ = ⟪x, word b (back w) y⟫_ℂ := by
  induction w generalizing x y with
  | nil => rfl
  | cons q w ih =>
    have e : back (q :: w) = back w ++ [(q.1, !q.2)] := by simp [back]
    have l : ⟪letter b q (word b w x), y⟫_ℂ = ⟪word b w x, letter b (q.1, !q.2) y⟫_ℂ := by
      obtain ⟨j, _ | _⟩ := q
      · simp [letter, adjoint_inner_right]
      · simp [letter, adjoint_inner_left]
    rw [e, word_cons, word_append, ← ih, l]
    simp [word]

theorem letter_turns (turns : ∀ s j v, b j (go s v) = χ j s • go s (b j v)) (s : S) (q : J × Bool) (v : V) : letter b q (go s v) = (if q.2 then conj (χ q.1 s) else χ q.1 s) • go s (letter b q v) := by
  obtain ⟨j, _ | _⟩ := q
  · simpa [letter] using turns s j v
  · simp only [letter, if_true]
    refine ext_inner_left ℂ fun u => ?_
    rw [← (go s).apply_symm_apply u, adjoint_inner_right, turns, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, adjoint_inner_right]

theorem word_turns (turns : ∀ s j v, b j (go s v) = χ j s • go s (b j v)) (s : S) (w : List (J × Bool)) (v : V) : word b w (go s v) = turned χ w s • go s (word b w v) := by
  induction w with
  | nil => simp [word, turned]
  | cons q w ih => rw [word_cons, ih, map_smul, letter_turns turns, word_cons, smul_smul, turned, turned, List.map_cons, List.prod_cons, mul_comm]

omit [CompleteSpace V] in
theorem Unchanging.phase (h : Unchanging go b χ p Ψ) (s : S) : conj (p s) * p s = 1 := by
  have := (go s).norm_map Ψ
  rw [h.rest, norm_smul, h.one, mul_one] at this
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]
  simp

/-- **What turns shows nothing** in a universe that does not change. -/
theorem Unchanging.silent (h : Unchanging go b χ p Ψ) {w : List (J × Bool)} (hw : ¬Inner χ w) : ⟪Ψ, word b w Ψ⟫_ℂ = 0 := by
  obtain ⟨s, hs⟩ := not_forall.mp hw
  have k := (go s).inner_map_map Ψ (word b w Ψ)
  have e := word_turns h.turns s w Ψ
  rw [h.rest, map_smul] at e
  have : turned χ w s * ⟪Ψ, word b w Ψ⟫_ℂ = ⟪Ψ, word b w Ψ⟫_ℂ := by
    calc _ = turned χ w s * ⟪go s Ψ, go s (word b w Ψ)⟫_ℂ := by rw [k]
      _ = ⟪go s Ψ, p s • word b w Ψ⟫_ℂ := by rw [e, inner_smul_right]
      _ = conj (p s) * p s * ⟪Ψ, word b w Ψ⟫_ℂ := by rw [h.rest, inner_smul_left, inner_smul_right, mul_assoc]
      _ = _ := by rw [h.phase, one_mul]
  have : (turned χ w s - 1) * ⟪Ψ, word b w Ψ⟫_ℂ = 0 := by linear_combination this
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)

section unique
variable {go' : S → V' ≃ₗᵢ[ℂ] V'} {b' : J → V' →L[ℂ] V'} {p' : S → ℂ} {Ψ' : V'}

/-- The sum of words that a list of weights describes, done to the state. -/
noncomputable def mix (b : J → V →L[ℂ] V) (Ψ : V) : (List (J × Bool) →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun w => word b w Ψ

/-- **All that can be reached** from the state `Ψ` with the things `b`: what words make of the state, sums of this, and limits. -/
noncomputable def reach (b : J → V →L[ℂ] V) (Ψ : V) : Submodule ℂ V := span (mix b Ψ)

theorem mix_single (b : J → V →L[ℂ] V) (Ψ : V) (w : List (J × Bool)) (c : ℂ) : mix b Ψ (Finsupp.single w c) = c • word b w Ψ := Finsupp.linearCombination_single _ _ _

theorem word_mem (b : J → V →L[ℂ] V) (Ψ : V) (w : List (J × Bool)) : word b w Ψ ∈ reach b Ψ := by
  have := span_mem (mix b Ψ) (Finsupp.single w 1)
  rwa [mix_single, one_smul] at this

/-- `T` takes `x` to `y`. -/
def Takes (T : reach b Ψ ≃ₗᵢ[ℂ] reach b' Ψ') (x : V) (y : V') : Prop := ∃ h : x ∈ reach b Ψ, (T ⟨x, h⟩ : V') = y

/-- **The same answers inside mean the same universe.** Two unchanging universes give the same answer to every question inside if and only if what can be reached in one is, state by state, what can be reached in the other. -/
theorem same_iff (h : Unchanging go b χ p Ψ) (h' : Unchanging go' b' χ p' Ψ') :
    (∀ w, Inner χ w → ⟪Ψ, word b w Ψ⟫_ℂ = ⟪Ψ', word b' w Ψ'⟫_ℂ) ↔ ∃ T : reach b Ψ ≃ₗᵢ[ℂ] reach b' Ψ', ∀ w, Takes T (word b w Ψ) (word b' w Ψ') := by
  constructor
  · intro inside
    have all : ∀ w, ⟪Ψ, word b w Ψ⟫_ℂ = ⟪Ψ', word b' w Ψ'⟫_ℂ := fun w => by
      by_cases hw : Inner χ w
      · exact inside w hw
      · rw [h.silent hw, h'.silent hw]
    have two : ∀ u w, ⟪word b u Ψ, word b w Ψ⟫_ℂ = ⟪word b' u Ψ', word b' w Ψ'⟫_ℂ := fun u w => by rw [word_back, word_back, ← word_append, ← word_append, all]
    have n : ∀ c, ‖mix b Ψ c‖ = ‖mix b' Ψ' c‖ := fun c => by
      have : ⟪mix b Ψ c, mix b Ψ c⟫_ℂ = ⟪mix b' Ψ' c, mix b' Ψ' c⟫_ℂ := by
        simp only [mix, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, two]
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, this]
    obtain ⟨T, hT⟩ := match_ _ _ n
    refine ⟨T, fun w => ⟨word_mem b Ψ w, ?_⟩⟩
    have := congrArg Subtype.val (hT (Finsupp.single w 1))
    have e : into (mix b Ψ) (Finsupp.single w 1) = ⟨word b w Ψ, word_mem b Ψ w⟩ := Subtype.ext (by simpa using mix_single b Ψ w 1)
    rw [e] at this
    exact this.trans (by simpa using mix_single b' Ψ' w 1)
  · rintro ⟨T, hT⟩ w -
    obtain ⟨m, e⟩ := hT []
    obtain ⟨n, f⟩ := hT w
    have := T.inner_map_map ⟨_, m⟩ ⟨_, n⟩
    rw [Submodule.coe_inner, Submodule.coe_inner, e, f] at this
    exact this.symm

variable {T : reach b Ψ ≃ₗᵢ[ℂ] reach b' Ψ'}

omit [CompleteSpace V'] in
theorem Takes.add {x y : V} {x' y' : V'} [CompleteSpace V'] {T : reach b Ψ ≃ₗᵢ[ℂ] reach b' Ψ'} (hx : Takes T x x') (hy : Takes T y y') : Takes T (x + y) (x' + y') := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hy
  exact ⟨add_mem h k, congrArg Subtype.val (T.map_add ⟨x, h⟩ ⟨y, k⟩)⟩

theorem Takes.smul {x : V} {x' : V'} (c : ℂ) (hx : Takes T x x') : Takes T (c • x) (c • x') := by
  obtain ⟨h, rfl⟩ := hx
  exact ⟨Submodule.smul_mem _ c h, congrArg Subtype.val (T.map_smul c ⟨x, h⟩)⟩

theorem Takes.sum {κ : Type*} (A : Finset κ) {x : κ → V} {x' : κ → V'} (hx : ∀ k, Takes T (x k) (x' k)) : Takes T (∑ k ∈ A, x k) (∑ k ∈ A, x' k) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨zero_mem _, congrArg Subtype.val (map_zero T)⟩
  | insert k A hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (hx k).add ih

theorem Takes.norm {x : V} {x' : V'} (hx : Takes T x x') : ‖x‖ = ‖x'‖ := by
  obtain ⟨h, rfl⟩ := hx
  exact (T.norm_map ⟨x, h⟩).symm

theorem Takes.inner {x y : V} {x' y' : V'} (hx : Takes T x x') (hy : Takes T y y') : ⟪x, y⟫_ℂ = ⟪x', y'⟫_ℂ := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hy
  exact (T.inner_map_map ⟨x, h⟩ ⟨y, k⟩).symm

/-- If `A` and `A'` do the same to all words, then they do the same to everything that can be reached. -/
theorem through (hT : ∀ w, Takes T (word b w Ψ) (word b' w Ψ')) {A : V →L[ℂ] V} {A' : V' →L[ℂ] V'} (hA : ∀ w, Takes T (A (word b w Ψ)) (A' (word b' w Ψ'))) {x : V} {x' : V'} (hx : Takes T x x') : Takes T (A x) (A' x') := by
  obtain ⟨h, rfl⟩ := hx
  have base : ∀ c, Takes T (mix b Ψ c) (mix b' Ψ' c) ∧ Takes T (A (mix b Ψ c)) (A' (mix b' Ψ' c)) := fun c => by
    simp only [mix, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact ⟨Takes.sum _ fun w => (hT w).smul _, Takes.sum _ fun w => (hA w).smul _⟩
  have d := into_dense (mix b Ψ)
  have stay : ∀ x : reach b Ψ, A x ∈ reach b Ψ := fun x =>
    d.induction_on (p := fun x : reach b Ψ => A x ∈ reach b Ψ) x ((Submodule.isClosed_topologicalClosure _).preimage (A.continuous.comp continuous_subtype_val)) fun c => (base c).2.1
  refine ⟨stay ⟨x, h⟩, ?_⟩
  refine d.induction_on (p := fun x : reach b Ψ => (T ⟨A x, stay x⟩ : V') = A' (T x)) ⟨x, h⟩ (isClosed_eq (continuous_subtype_val.comp (T.continuous.comp ((A.continuous.comp continuous_subtype_val).subtype_mk _))) (A'.continuous.comp (continuous_subtype_val.comp T.continuous))) fun c => ?_
  obtain ⟨⟨m1, e1⟩, m2, e2⟩ := base c
  exact e2.trans (congrArg A' e1.symm)

/-- **The things are the same** in both universes, on everything that can be reached. -/
theorem things (hT : ∀ w, Takes T (word b w Ψ) (word b' w Ψ')) (j : J) {x : V} {x' : V'} (hx : Takes T x x') : Takes T (b j x) (b' j x') ∧ Takes T (adjoint (b j) x) (adjoint (b' j) x') := by
  have k : ∀ q, Takes T (letter b q x) (letter b' q x') := fun q => through hT (fun w => by
    rw [← word_cons, ← word_cons]
    exact hT _) hx
  exact ⟨by simpa [letter] using k (j, false), by simpa [letter] using k (j, true)⟩

theorem turned_size (size : ∀ j s, ‖χ j s‖ = 1) (w : List (J × Bool)) (s : S) : ‖turned χ w s‖ = 1 := by
  induction w with
  | nil => simp [turned]
  | cons q w ih =>
    rw [turned, List.map_cons, List.prod_cons, norm_mul]
    rw [turned] at ih
    rw [ih, mul_one]
    split_ifs
    · rw [Complex.norm_conj, size]
    · exact size _ _

/-- **The movement is the same**, up to a number that has no effect on anything. -/
theorem movement (h : Unchanging go b χ p Ψ) (h' : Unchanging go' b' χ p' Ψ') (size : ∀ j s, ‖χ j s‖ = 1) (hT : ∀ w, Takes T (word b w Ψ) (word b' w Ψ')) (s : S) {x : V} {x' : V'} (hx : Takes T x x') :
    Takes T (conj (p s) • go s x) (conj (p' s) • go' s x') := by
  have k : ∀ w, conj (turned χ w s) * turned χ w s = 1 := fun w => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turned_size size]; simp
  have e : ∀ w, conj (p s) • go s (word b w Ψ) = conj (turned χ w s) • word b w Ψ := fun w => by
    have := word_turns h.turns s w Ψ
    rw [h.rest, map_smul] at this
    calc _ = (conj (turned χ w s) * conj (p s)) • (turned χ w s • go s (word b w Ψ)) := by rw [smul_smul, mul_right_comm, k, one_mul]
      _ = _ := by rw [← this, smul_smul, mul_assoc, h.phase, mul_one]
  have e' : ∀ w, conj (p' s) • go' s (word b' w Ψ') = conj (turned χ w s) • word b' w Ψ' := fun w => by
    have := word_turns h'.turns s w Ψ'
    rw [h'.rest, map_smul] at this
    calc _ = (conj (turned χ w s) * conj (p' s)) • (turned χ w s • go' s (word b' w Ψ')) := by rw [smul_smul, mul_right_comm, k, one_mul]
      _ = _ := by rw [← this, smul_smul, mul_assoc, h'.phase, mul_one]
  exact through hT (A := conj (p s) • ((go s).toContinuousLinearEquiv : V →L[ℂ] V)) (A' := conj (p' s) • ((go' s).toContinuousLinearEquiv : V' →L[ℂ] V')) (fun w => by
    have := (hT w).smul (conj (turned χ w s))
    rw [← e, ← e'] at this
    exact this) hx

/-- The movement does nothing to a word but multiply it by a number. So everything that can be reached is made of states with definite energies. -/
theorem Unchanging.sharp (h : Unchanging go b χ p Ψ) (size : ∀ j s, ‖χ j s‖ = 1) (w : List (J × Bool)) (s : S) : go s (word b w Ψ) = (p s * conj (turned χ w s)) • word b w Ψ := by
  have := word_turns h.turns s w Ψ
  rw [h.rest, map_smul] at this
  have k : conj (turned χ w s) * turned χ w s = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turned_size size]; simp
  calc _ = (conj (turned χ w s) * turned χ w s) • go s (word b w Ψ) := by rw [k, one_smul]
    _ = _ := by rw [mul_smul, ← this, smul_smul, mul_comm]

/-- **The movement is smooth on everything that can be reached**, if the things turn smoothly. This is not assumed of the universe. -/
theorem Unchanging.smooth [TopologicalSpace S] (h : Unchanging go b χ p Ψ) (size : ∀ j s, ‖χ j s‖ = 1) (hχ : ∀ j, Continuous (χ j)) (hp : Continuous p) {x : V} (hx : x ∈ reach b Ψ) : Continuous fun s => go s x := by
  have ht : ∀ w, Continuous (turned χ w) := fun w => by
    induction w with
    | nil => exact continuous_const
    | cons q w ih =>
      have : turned χ (q :: w) = fun s => (if q.2 then conj (χ q.1 s) else χ q.1 s) * turned χ w s := by
        funext s
        rw [turned, List.map_cons, List.prod_cons, turned]
      rw [this]
      refine Continuous.mul ?_ ih
      split_ifs
      · exact Complex.continuous_conj.comp (hχ _)
      · exact hχ _
  have base : ∀ c, Continuous fun s => go s (mix b Ψ c) := fun c => by
    simp only [mix, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h.sharp size]
    exact continuous_finset_sum _ fun w _ => ((hp.mul (Complex.continuous_conj.comp (ht w))).smul continuous_const).const_smul _
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨y, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp (show x ∈ closure (Set.range (mix b Ψ)) from by simpa [reach, span, ← SetLike.mem_coe] using hx) (ε / 3) (by positivity)
  filter_upwards [Metric.continuousAt_iff'.mp (base c).continuousAt (ε / 3) (by positivity)] with r hr
  have d1 : dist (go r x) (go r (mix b Ψ c)) < ε / 3 := by rwa [LinearIsometryEquiv.dist_map]
  have d2 : dist (go s (mix b Ψ c)) (go s x) < ε / 3 := by rwa [LinearIsometryEquiv.dist_map, dist_comm]
  have := dist_triangle4 (go r x) (go r (mix b Ψ c)) (go s (mix b Ψ c)) (go s x)
  linarith

/-- **The time is the same.** Let some of the things be the hands of clocks. Then the moments of one universe are the moments of the other. -/
theorem moments {ι : Type*} [Fintype ι] (c : ι → J) (hT : ∀ w, Takes T (word b w Ψ) (word b' w Ψ')) (K : ℕ) (θ : ℝ) : Takes T (OneTime.moment (fun i => b (c i)) Ψ K θ) (OneTime.moment (fun i => b' (c i)) Ψ' K θ) := by
  have m : ∀ {x x'}, Takes T x x' → Takes T (Accord.mean (fun i => b (c i)) x) (Accord.mean (fun i => b' (c i)) x') := fun {x x'} hx => by
    rw [Accord.mean_apply, Accord.mean_apply]
    exact (Takes.sum _ fun i => (things hT (c i) hx).1).smul _
  have l : ∀ l : ℕ, Takes T ((Accord.mean (fun i => b (c i)) ^ l) Ψ) ((Accord.mean (fun i => b' (c i)) ^ l) Ψ') := fun l => by
    induction l with
    | zero => exact hT []
    | succ l ih =>
      rw [pow_succ', pow_succ']
      exact m ih
  refine (Takes.sum _ fun k => ?_).smul _
  rw [Instants.rung, Instants.rung, (l k).norm]
  exact ((l k).smul _).smul _

end unique

#print axioms span_mem
#print axioms into_dense
#print axioms carry
#print axioms match_
#print axioms word_cons
#print axioms word_append
#print axioms word_back
#print axioms letter_turns
#print axioms word_turns
#print axioms Unchanging.phase
#print axioms Unchanging.silent
#print axioms mix_single
#print axioms word_mem
#print axioms same_iff
#print axioms Takes.add
#print axioms Takes.smul
#print axioms Takes.sum
#print axioms Takes.norm
#print axioms Takes.inner
#print axioms through
#print axioms things
#print axioms turned_size
#print axioms movement
#print axioms Unchanging.sharp
#print axioms Unchanging.smooth
#print axioms moments
end Same
