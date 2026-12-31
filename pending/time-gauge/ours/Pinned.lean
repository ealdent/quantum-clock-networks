import Unaided
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **The comparisons of the clocks fix the universe without change.** A word in the hands and their adjoints is balanced if it has as many hands as adjoints. A balanced word is a comparison of clocks: no movement makes a difference to it. This page shows that two universes without change in which all balanced words show the same are the same universe, with the movement and the moments, as far as anything can be reached. The universe that `Unaided` builds is therefore the only one. Comparisons of pairs alone do not do this. -/
namespace Pinned
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Anyhow Nochoice Same Accord OneTime ContinuousLinearMap Unaided

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V'] {ι : Type*}

/-- The number of hands in a word minus the number of adjoints. -/
def excess (w : List (ι × Bool)) : ℤ := (w.map fun q => if q.2 then (-1 : ℤ) else 1).sum

/-- A word with as many hands as adjoints: a comparison of clocks. -/
def Balanced (w : List (ι × Bool)) : Prop := excess w = 0

omit [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem conj_turn (θ : ℝ) : conj (turn θ) = turn (-θ) := by
  rw [turn, turn, ← Complex.exp_conj]
  simp

/-- A word turns by its excess. -/
theorem turned_eq (ω : ℝ) (w : List (ι × Bool)) (s : ℝ) : turned (fun (_ : ι) t => turn (ω * t)) w s = turn (excess w * (ω * s)) := by
  induction w with
  | nil => simp [turned, excess, turn]
  | cons q w ih =>
    have e : turned (fun (_ : ι) t => turn (ω * t)) (q :: w) s = (if q.2 then conj (turn (ω * s)) else turn (ω * s)) * turned (fun (_ : ι) t => turn (ω * t)) w s := by
      simp [turned]
    have x : excess (q :: w) = (if q.2 then (-1 : ℤ) else 1) + excess w := by simp [excess]
    rw [e, ih, x]
    obtain ⟨j, _ | _⟩ := q
    · simp only [Bool.false_eq_true, if_false]
      rw [mul_comm, ← turn_add]
      congr 1
      push_cast
      ring
    · simp only [if_true]
      rw [conj_turn, mul_comm, ← turn_add]
      congr 1
      push_cast
      ring

/-- **The comparisons are exactly the words that no movement touches**, whatever the rate is. -/
theorem inner_iff {ω : ℝ} (runs : ω ≠ 0) (w : List (ι × Bool)) : Inner (fun (_ : ι) (t : ℝ) => turn (ω * t)) w ↔ Balanced w := by
  constructor
  · intro h
    by_contra e
    have e' : (excess w : ℝ) ≠ 0 := by exact_mod_cast e
    have := h (Real.pi / (ω * excess w))
    rw [turned_eq, show (excess w : ℝ) * (ω * (Real.pi / (ω * excess w))) = Real.pi by field_simp, turn, Complex.exp_pi_mul_I] at this
    norm_num at this
  · intro h s
    rw [turned_eq, h]
    simp [turn]

variable {go : ℝ → V ≃ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {Ψ : V} {go' : ℝ → V' ≃ₗᵢ[ℂ] V'} {a' : ι → V' →L[ℂ] V'} {Ψ' : V'} {ω : ℝ}

/-- **A word that is not a comparison shows nothing** in a universe without change. -/
theorem quiet (h : Unchanging go a (fun _ t => turn (ω * t)) (fun _ => 1) Ψ) (runs : ω ≠ 0) {w : List (ι × Bool)} (hw : ¬Balanced w) : ⟪Ψ, word a w Ψ⟫_ℂ = 0 :=
  h.silent fun i => hw ((inner_iff runs w).mp i)

/-- **The comparisons fix the universe, the movement and the moments.** Take two universes without change with clocks of the same names, whose hands turn at the rate `ω`. Every comparison of clocks, of any length, shows the same in both if and only if there is a map `T` that keeps lengths, from all that can be reached in the first to all that can be reached in the second, which takes the state to the state, every hand and its adjoint to its partner, the movement to the movement, and every moment to the same moment. -/
theorem fixed [Fintype ι] (h : Unchanging go a (fun _ t => turn (ω * t)) (fun _ => 1) Ψ) (h' : Unchanging go' a' (fun _ t => turn (ω * t)) (fun _ => 1) Ψ') (runs : ω ≠ 0) :
    (∀ w, Balanced w → ⟪Ψ, word a w Ψ⟫_ℂ = ⟪Ψ', word a' w Ψ'⟫_ℂ) ↔
      ∃ T : reach a Ψ ≃ₗᵢ[ℂ] reach a' Ψ', Takes T Ψ Ψ' ∧
        (∀ i x x', Takes T x x' → Takes T (a i x) (a' i x') ∧ Takes T (adjoint (a i) x) (adjoint (a' i) x')) ∧
        (∀ s x x', Takes T x x' → Takes T (go s x) (go' s x')) ∧
        ∀ K θ, Takes T (moment a Ψ K θ) (moment a' Ψ' K θ) := by
  constructor
  · intro eq
    obtain ⟨T, hT⟩ := (same_iff h h').mp fun w hw => eq w ((inner_iff runs w).mp hw)
    refine ⟨T, hT [], fun i x x' hx => things hT i hx, fun s x x' hx => ?_, fun K θ => Same.moments id hT K θ⟩
    simpa using movement h h' (fun _ s => turn_norm _) hT s hx
  · rintro ⟨T, h0, hh, -, -⟩ w hw
    have hT : ∀ w, Takes T (word a w Ψ) (word a' w Ψ') := fun w => by
      induction w with
      | nil => exact h0
      | cons q w ih =>
        rw [word_cons, word_cons]
        obtain ⟨j, _ | _⟩ := q
        · simpa [letter] using (hh j _ _ ih).1
        · simpa [letter] using (hh j _ _ ih).2
    exact (same_iff h h').mpr ⟨T, hT⟩ w ((inner_iff runs w).mpr hw)

/-- **The built universe is the only one.** Take one state `Φ` and operators `a i` on the physical states, and the universe that `Unaided` builds from them. Let there be any other universe without change, with hands that turn at the rate `ω`, in which every comparison of clocks shows what the same word in the `a i` shows in `Φ`. Then it is the built one: `T` takes state to state, hands to hands, movement to movement and moments to moments. So the parameter of the built universe is not a choice. -/
theorem forced [Fintype ι] {b : ι → V →L[ℂ] V} {Φ : V} (one : ‖Φ‖ = 1) (h' : Unchanging go' a' (fun _ t => turn (ω * t)) (fun _ => 1) Ψ') (runs : ω ≠ 0)
    (answers : ∀ w, Balanced w → ⟪Ψ', word a' w Ψ'⟫_ℂ = ⟪Φ, word b w Φ⟫_ℂ) :
    ∃ T : reach (hand ω b) (all Φ) ≃ₗᵢ[ℂ] reach a' Ψ', Takes T (all Φ) Ψ' ∧
      (∀ i x x', Takes T x x' → Takes T (hand ω b i x) (a' i x') ∧ Takes T (adjoint (hand ω b i) x) (adjoint (a' i) x')) ∧
      (∀ s x x', Takes T x x' → Takes T (Anyhow.go (idle ℝ V) s x) (go' s x')) ∧
      ∀ K θ, Takes T (moment (hand ω b) (all Φ) K θ) (moment a' Ψ' K θ) := by
  obtain ⟨u, ans⟩ := one_instant (G := ℝ) (χ := fun (_ : ι) t => turn (ω * t)) one (fun _ => turn_split ω) (fun _ t => turn_norm _) b
  exact (fixed u h' runs).mp fun w hw => by
    rw [answers w hw]
    exact ans w ((inner_iff runs w).mpr hw)

/-- The hypotheses of `forced` are met by the built universe itself, so `fixed` and `forced` are not empty. -/
theorem built {b : ι → V →L[ℂ] V} {Φ : V} (one : ‖Φ‖ = 1) (runs : ω ≠ 0) :
    Unchanging (Anyhow.go (idle ℝ V)) (hand ω b) (fun _ t => turn (ω * t)) (fun _ => 1) (all Φ) ∧ ∀ w, Balanced w → ⟪all Φ, word (hand ω b) w (all Φ)⟫_ℂ = ⟪Φ, word b w Φ⟫_ℂ := by
  obtain ⟨u, ans⟩ := one_instant (G := ℝ) (χ := fun (_ : ι) t => turn (ω * t)) one (fun _ => turn_split ω) (fun _ t => turn_norm _) b
  exact ⟨u, fun w hw => ans w ((inner_iff runs w).mpr hw)⟩

section pairs
variable {x y : V}

/-- The operator that takes `x` to `y` and everything at a right angle to `x` to zero. -/
noncomputable def once (x y : V) : V →L[ℂ] V := (innerSL ℂ x).smulRight y

omit [CompleteSpace V] in
theorem once_apply (x y v : V) : once x y v = ⟪x, v⟫_ℂ • y := rfl

theorem balanced_pair (i j : ι) : Balanced [(i, true), (j, false)] := by simp [Balanced, excess]

theorem balanced_four (i : ι) : Balanced [(i, true), (i, true), (i, false), (i, false)] := by simp [Balanced, excess]

/-- The comparison of two hands in the built universe is the comparison of the operators in `Φ`. -/
theorem pair_built {b : ι → V →L[ℂ] V} {Φ : V} (one : ‖Φ‖ = 1) (runs : ω ≠ 0) (i j : ι) : ⟪hand ω b i (all Φ), hand ω b j (all Φ)⟫_ℂ = ⟪b i Φ, b j Φ⟫_ℂ := by
  have := (built (b := b) one runs).2 _ (balanced_pair i j)
  rwa [pair, pair, adjoint_inner_right, adjoint_inner_right] at this

/-- **Comparisons of pairs do not fix the universe.** Take two clocks. In one universe both hands leave the state as it is. In the other both take `x` to `y` and `y` to nothing. In both universes every hand makes a state of length one of the state of the whole, the two hands make the same state, and every comparison of a pair shows exactly one. But no map as in `fixed` exists between them: a comparison with four letters shows one in the first universe and zero in the second. So pairs fix the first step of the common hand, and nothing about the second. -/
theorem pairs_fail (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) (runs : ω ≠ 0) :
    (∀ i j : Fin 2, ⟪hand ω (fun _ : Fin 2 => (1 : V →L[ℂ] V)) i (all x), hand ω (fun _ : Fin 2 => (1 : V →L[ℂ] V)) j (all x)⟫_ℂ = 1 ∧
        ⟪hand ω (fun _ : Fin 2 => once x y) i (all x), hand ω (fun _ : Fin 2 => once x y) j (all x)⟫_ℂ = 1) ∧
      ¬∃ T : reach (hand ω fun _ : Fin 2 => (1 : V →L[ℂ] V)) (all x) ≃ₗᵢ[ℂ] reach (hand ω fun _ : Fin 2 => once x y) (all x), Takes T (all x) (all x) ∧
        (∀ i z z', Takes T z z' → Takes T (hand ω (fun _ : Fin 2 => (1 : V →L[ℂ] V)) i z) (hand ω (fun _ : Fin 2 => once x y) i z') ∧
          Takes T (adjoint (hand ω (fun _ : Fin 2 => (1 : V →L[ℂ] V)) i) z) (adjoint (hand ω (fun _ : Fin 2 => once x y) i) z')) ∧
        (∀ s z z', Takes T z z' → Takes T (Anyhow.go (idle ℝ V) s z) (Anyhow.go (idle ℝ V) s z')) ∧
        ∀ K θ, Takes T (moment (hand ω fun _ : Fin 2 => (1 : V →L[ℂ] V)) (all x) K θ) (moment (hand ω fun _ : Fin 2 => once x y) (all x) K θ) := by
  have xx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have yy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  have o1 : once x y x = y := by rw [once_apply, xx, one_smul]
  have o2 : once x y y = 0 := by rw [once_apply, hxy, zero_smul]
  refine ⟨fun i j => ⟨?_, ?_⟩, fun e => ?_⟩
  · rw [pair_built hx runs]
    simpa using xx
  · rw [pair_built hx runs, o1]
    exact yy
  · have b1 := built (ω := ω) (b := fun _ : Fin 2 => (1 : V →L[ℂ] V)) hx runs
    have b2 := built (ω := ω) (b := fun _ : Fin 2 => once x y) hx runs
    have := (fixed b1.1 b2.1 runs).mpr e _ (balanced_four 0)
    rw [b1.2 _ (balanced_four 0), b2.2 _ (balanced_four 0)] at this
    have l : word (fun _ : Fin 2 => (1 : V →L[ℂ] V)) [(0, true), (0, true), (0, false), (0, false)] x = x := by
      have a1 : adjoint (1 : V →L[ℂ] V) = 1 := by rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
      simp [word, letter, a1]
    have r : word (fun _ : Fin 2 => once x y) [(0, true), (0, true), (0, false), (0, false)] x = 0 := by
      simp [word, letter, o1, o2]
    rw [l, r, xx, inner_zero_right] at this
    exact one_ne_zero this

/-- There are states as `pairs_fail` needs them. -/
theorem pairs_case : ∃ x y : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 :=
  ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, by simp, by simp, by simp [EuclideanSpace.inner_single_left]⟩
end pairs

#print axioms conj_turn
#print axioms turned_eq
#print axioms inner_iff
#print axioms quiet
#print axioms fixed
#print axioms forced
#print axioms built
#print axioms once_apply
#print axioms balanced_pair
#print axioms balanced_four
#print axioms pair_built
#print axioms pairs_fail
#print axioms pairs_case
end Pinned
