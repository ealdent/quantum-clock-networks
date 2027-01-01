import Anyhow
import Same

/- **Exactly one unchanging universe for every universe.** Take any universe, changing or not, with things in it that turn evenly or not at all. There is a universe that does not change and gives the same answer to every question inside. It is the only one, as far as anything can be reached. And the universe need not be known at all outside times: its state at one instant is enough, if one says how each thing turns. -/
namespace Nochoice
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Anyhow Same Accord OneTime ContinuousLinearMap

variable {G : Type*} [AddCommGroup G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {J : Type*}
variable {U : G → V ≃ₗᵢ[ℂ] V} {b : J → V →L[ℂ] V} {χ : J → G → ℂ} {Φ : V}

theorem thing_word (b : J → V →L[ℂ] V) (w : List (J × Bool)) : word (fun j => thing G (b j)) w = thing G (word b w) := by
  have l : ∀ q, letter (fun j => thing G (b j)) q = thing G (letter b q) := fun q => by
    obtain ⟨j, _ | _⟩ := q
    · simp [letter]
    · simp only [letter, if_true]
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, map_star]
  rw [word, word, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => l q

/-- The history is a universe without change, with the same things in it. -/
theorem unchanging (one : ‖Φ‖ = 1) (add : ∀ j s t, χ j (s + t) = χ j s * χ j t) (turns : ∀ t j v, b j (U t v) = χ j t • U t (b j v)) : Unchanging (go U) (fun j => thing G (b j)) χ (fun _ => 1) (still U Φ) where
  one := (still_norm U Φ).trans one
  rest s := by rw [one_smul]; exact go_still U s Φ
  turns s j v := go_thing (add j) (fun t v => turns t j v) s v

omit [AddCommGroup G] in
/-- A question inside is one that the outside time makes no difference to. -/
theorem inner_inside (turns : ∀ t j v, b j (U t v) = χ j t • U t (b j v)) {w : List (J × Bool)} (hw : Inner χ w) : Inside U (word b w) := fun t v => by
  rw [word_turns turns, hw, one_smul]

/-- **Exactly one.** `U t` is what the universe has done up to the outside time `t`. The things `b j` in it turn by `χ j t`, and the state is `Φ`. The history of this universe does not change and gives the same answers. Let there be any other universe that does not change and gives the same answer to every question inside as this universe does at some outside time `t`. Then it is the history: `T` takes one to the other, state by state, with all things in it and with the movement. -/
theorem exactly_one (one : ‖Φ‖ = 1) (add : ∀ j s t, χ j (s + t) = χ j s * χ j t) (size : ∀ j s, ‖χ j s‖ = 1) (turns : ∀ t j v, b j (U t v) = χ j t • U t (b j v))
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V'] {go' : G → V' ≃ₗᵢ[ℂ] V'} {b' : J → V' →L[ℂ] V'} {p' : G → ℂ} {Ψ' : V'} (h' : Unchanging go' b' χ p' Ψ')
    (t : G) (answers : ∀ w, Inner χ w → ⟪Ψ', word b' w Ψ'⟫_ℂ = ⟪U t Φ, word b w (U t Φ)⟫_ℂ) :
    ∃ T : reach (fun j => thing G (b j)) (still U Φ) ≃ₗᵢ[ℂ] reach b' Ψ',
      Takes T (still U Φ) Ψ' ∧
      (∀ j x x', Takes T x x' → Takes T (thing G (b j) x) (b' j x') ∧ Takes T (adjoint (thing G (b j)) x) (adjoint (b' j) x')) ∧
      ∀ s x x', Takes T x x' → Takes T (go U s x) (conj (p' s) • go' s x') := by
  have h := unchanging one add turns
  obtain ⟨T, hT⟩ := (same_iff h h').mp fun w hw => by
    rw [thing_word, answers w hw]
    exact same (inner_inside turns hw) Φ t
  refine ⟨T, hT [], fun j x x' hx => things hT j hx, fun s x x' hx => ?_⟩
  simpa using movement h h' size hT s hx

/-! ### One instant is enough -/

/-- The thing `B`, turned by `χ t` in the entry for the outside time `t`. -/
noncomputable def spun (χ : G → ℂ) (B : V →L[ℂ] V) : World G V →L[ℂ] World G V := push 0 fun t => χ t • B

omit [AddCommGroup G] [CompleteSpace V] in
theorem spun_held {χ : G → ℂ} (size : ∀ t, ‖χ t‖ = 1) (B : V →L[ℂ] V) : Held fun t => χ t • B := ⟨‖B‖, fun t => by rw [norm_smul, size, one_mul]⟩

omit [CompleteSpace V] in
theorem spun_small {χ : G → ℂ} (size : ∀ t, ‖χ t‖ = 1) (B : V →L[ℂ] V) : ‖spun χ B‖ ≤ ‖B‖ := push_small (fun t => by rw [norm_smul, size, one_mul]) 0

omit [CompleteSpace V] in
theorem spun_as {χ : G → ℂ} (size : ∀ t, ‖χ t‖ = 1) (B : V →L[ℂ] V) {f : G → V} (hf : Held f) : spun χ B (as f) = as fun t => χ t • B (f t) := by
  rw [spun, push_as (spun_held size B) hf]
  simp

theorem spun_star {χ : G → ℂ} (size : ∀ t, ‖χ t‖ = 1) (B : V →L[ℂ] V) : adjoint (spun χ B) = spun (fun t => conj (χ t)) (adjoint B) := by
  rw [spun, push_star (spun_held size B), spun]
  congr 1
  funext t
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul]
  rfl

variable (G V) in
/-- Nothing happens. -/
noncomputable def idle : G → V ≃ₗᵢ[ℂ] V := fun _ => LinearIsometryEquiv.refl ℂ V

omit [CompleteSpace V] in
theorem spun_turns {χ : G → ℂ} (size : ∀ t, ‖χ t‖ = 1) (add : ∀ s t, χ (s + t) = χ s * χ t) (B : V →L[ℂ] V) (s : G) (x : World G V) : spun χ B (go (idle G V) s x) = χ s • go (idle G V) s (spun χ B x) := by
  refine every (p := fun x => spun χ B (go (idle G V) s x) = χ s • go (idle G V) s (spun χ B x)) (isClosed_eq ((spun χ B).continuous.comp (go _ s).continuous) (((go _ s).continuous.comp (spun χ B).continuous).const_smul _)) (fun f hf => ?_) x
  have h1 := shift_held (idle G V) s hf
  have h2 : Held fun t => χ t • B (f t) := by simpa using (spun_held size B).pushed hf 0
  beta_reduce
  rw [go_as _ s hf, spun_as size B h1, spun_as size B hf, go_as _ s h2, ← as_smul _ (shift_held (idle G V) s h2)]
  refine congrArg as (funext fun t => ?_)
  show χ t • B (f (t - s)) = χ s • χ (t - s) • B (f (t - s))
  rw [smul_smul, ← add, add_sub_cancel]

theorem spun_word (size : ∀ j t, ‖χ j t‖ = 1) (w : List (J × Bool)) (Φ : V) : word (fun j => spun (χ j) (b j)) w (still (idle G V) Φ) = as fun t => turned χ w t • word b w Φ := by
  have held : ∀ w, Held fun t : G => turned χ w t • word b w Φ := fun w => ⟨‖word b w Φ‖, fun t => by rw [norm_smul, turned_size size, one_mul]⟩
  induction w with
  | nil =>
    refine congrArg as (funext fun t => ?_)
    simp [turned, word, idle]
  | cons q w ih =>
    rw [word_cons, ih]
    obtain ⟨j, _ | _⟩ := q
    · simp only [letter, Bool.false_eq_true, if_false]
      rw [spun_as (size j) _ (held w)]
      refine congrArg as (funext fun t => ?_)
      rw [map_smul, smul_smul, word_cons]
      simp [turned, letter]
    · simp only [letter, if_true]
      rw [spun_star (size j), spun_as (fun t => by rw [Complex.norm_conj, size]) _ (held w)]
      refine congrArg as (funext fun t => ?_)
      rw [map_smul, smul_smul, word_cons]
      simp [turned, letter]

/-- **One instant is enough.** Let `Φ` be the state of a universe at one instant. No law is given, and nothing is known about any other time. For each thing `b j` one says by which `χ j` it is to turn. Then there is a universe that does not change at all, in which every thing turns as said, and in which every question inside has the answer that it has in `Φ`. So one instant does not tell whether there is an outside time, and it does not tell the law either. -/
theorem one_instant (one : ‖Φ‖ = 1) (add : ∀ j s t, χ j (s + t) = χ j s * χ j t) (size : ∀ j t, ‖χ j t‖ = 1) (b : J → V →L[ℂ] V) :
    Unchanging (go (idle G V)) (fun j => spun (χ j) (b j)) χ (fun _ => 1) (still (idle G V) Φ) ∧
      ∀ w, Inner χ w → ⟪still (idle G V) Φ, word (fun j => spun (χ j) (b j)) w (still (idle G V) Φ)⟫_ℂ = ⟪Φ, word b w Φ⟫_ℂ := by
  refine ⟨⟨(still_norm _ Φ).trans one, fun s => by rw [one_smul]; exact go_still _ s Φ, fun s j v => spun_turns (size j) (add j) (b j) s v⟩, fun w hw => ?_⟩
  rw [spun_word size, still, as_inner (history_held _ Φ) ⟨‖word b w Φ‖, fun t => by rw [norm_smul, turned_size size, one_mul]⟩]
  simp only [hw _, one_smul]
  exact overall_const (G := G) ⟪Φ, word b w Φ⟫_ℂ

/-- **The whole history and one instant of it give the same unchanging universe.** Let the things turn by `χ` in a universe that changes in any way. Its history on the one hand, and what `one_instant` makes of its state at any single outside time `t` on the other hand, agree state by state in all that can be reached, with all things in them. So nothing about the inside is lost if only one instant is kept, provided that one knows how each thing turns. -/
theorem history_instant (one : ‖Φ‖ = 1) (add : ∀ j s t, χ j (s + t) = χ j s * χ j t) (size : ∀ j s, ‖χ j s‖ = 1) (turns : ∀ t j v, b j (U t v) = χ j t • U t (b j v)) (t : G) :
    ∃ T : reach (fun j => thing G (b j)) (still U Φ) ≃ₗᵢ[ℂ] reach (fun j => spun (χ j) (b j)) (still (idle G V) (U t Φ)),
      Takes T (still U Φ) (still (idle G V) (U t Φ)) ∧ ∀ j x x', Takes T x x' → Takes T (thing G (b j) x) (spun (χ j) (b j) x') := by
  obtain ⟨u, answers⟩ := one_instant (Φ := U t Φ) (((U t).norm_map Φ).trans one) add size b
  obtain ⟨T, h1, h2, -⟩ := exactly_one one add size turns u t answers
  exact ⟨T, h1, fun j x x' hx => (h2 j x x' hx).1⟩

/-- To compare the hand `j` with the hand `i` is a word. -/
theorem pair (b : J → V →L[ℂ] V) (i j : J) (v : V) : word b [(i, true), (j, false)] v = adjoint (b i) (b j v) := by
  rw [word_cons, word_cons]
  simp [letter, word]

/-- **A time from one instant.** At one instant the pairs of `N` clocks agree with more than `(K - 1) / N`. Nothing else is given. Then there is a universe without change in which the hands turn at any rate `ω` that one likes, in which the clocks agree as well as at that instant, and which is an equal sum of `K` moments. The movement leads from each moment to the next, and the clocks show which moment it is. -/
theorem glance {ι : Type*} [Fintype ι] {a : ι → V →L[ℂ] V} (one : ‖Φ‖ = 1) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) {ω : ℝ} (runs : ω ≠ 0) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Φ) :
    ∃ (Ψ : World ℝ V) (move : ℝ → World ℝ V →ₗᵢ[ℂ] World ℝ V) (hand : ι → World ℝ V →L[ℂ] World ℝ V),
      Timeless move hand ω Ψ ∧ (∀ t, move t Ψ = Ψ) ∧ accord hand Ψ = accord a Φ ∧
      Orthonormal ℂ (fun k : Fin K => moment hand Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment hand Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, move t (moment hand Ψ K θ) = p • moment hand Ψ K (θ + ω * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(accord a Φ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment hand Ψ K θ, mean hand (moment hand Ψ K θ)⟫_ℂ = s * turn θ := by
  have size : ∀ (_ : ι) (t : ℝ), ‖turn (ω * t)‖ = 1 := fun _ t => turn_norm _
  have k : ∀ t, turn (ω * t) * conj (turn (ω * t)) = 1 := fun t => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  obtain ⟨u, answers⟩ := one_instant (G := ℝ) (χ := fun (_ : ι) t => turn (ω * t)) one (fun _ => turn_split ω) size a
  have T : Timeless (fun t => (go (idle ℝ V) t).toLinearIsometry) (fun i => spun (fun t => turn (ω * t)) (a i)) ω (still (idle ℝ V) Φ) := by
    refine ⟨u.one, fun t => ⟨1, u.rest t⟩, fun i => (spun_small (turn_norm <| ω * ·) (a i)).trans (small i), fun i j hij => ?_, fun t i v => u.turns t i v, runs⟩
    rw [spun_star (size j)]
    refine agree fun f hf => ?_
    have h1 : ∀ B : V →L[ℂ] V, Held fun t => turn (ω * t) • B (f t) := fun B => by simpa using (spun_held (turn_norm <| ω * ·) B).pushed hf 0
    have h2 : ∀ B : V →L[ℂ] V, Held fun t => conj (turn (ω * t)) • B (f t) := fun B => by simpa using (spun_held (χ := fun t => conj (turn (ω * t))) (fun t => by rw [Complex.norm_conj, turn_norm]) B).pushed hf 0
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, spun_as (size j) _ hf, spun_as (fun t => by rw [Complex.norm_conj, turn_norm]) _ hf, spun_as (size i) _ (h2 _), spun_as (fun t => by rw [Complex.norm_conj, turn_norm]) _ (h1 _)]
    refine congrArg as (funext fun t => ?_)
    rw [map_smul, map_smul, smul_smul, smul_smul, mul_comm (conj _)]
    congr 1
    exact DFunLike.congr_fun (separate i j hij) (f t)
  have c : accord (fun i => spun (fun t => turn (ω * t)) (a i)) (still (idle ℝ V) Φ) = accord a Φ := by
    rw [accord, accord]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := answers [(i, true), (j, false)] fun t => by simp [turned, mul_comm, k]
    rw [pair, pair, adjoint_inner_right, adjoint_inner_right] at this
    rw [this]
  obtain ⟨e1, e2, e3, e4⟩ := T.emerges hK (by rwa [c])
  rw [c] at e4
  exact ⟨_, _, _, T, fun t => go_still _ t Φ, c, e1, e2, e3, e4⟩

#print axioms thing_word
#print axioms unchanging
#print axioms inner_inside
#print axioms exactly_one
#print axioms spun_held
#print axioms spun_small
#print axioms spun_as
#print axioms spun_star
#print axioms spun_turns
#print axioms spun_word
#print axioms one_instant
#print axioms history_instant
#print axioms pair
#print axioms glance
end Nochoice
