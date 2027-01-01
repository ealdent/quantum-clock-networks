import Restmoves

/- **What two strong waves do to the rest of the world, seen along the common course of their hands.** Two waves have the frequencies `f` and `g`. The rest of the world is anything with a law `R` of its own, as in `Anyrest`, and each wave acts on it by a bounded quantity. The state of all of it has one exact energy, so it never changes (`Both`). Let the hands of both waves go on together, each at the rate of its wave. Then the rest obeys Schrödinger's equation in both classical waves, up to the rests of both waves (`pair_moves`, `pair_history`). The rests at all places of both hands and in all blocks together are small, wherever the hands began (`all_sides`). `Clocksagree` draws the conclusions. -/
namespace Commonhands
open ContinuousLinearMap MeasureTheory Blocks Blockforce Anyrest Restmoves
open OneTime (turn turn_norm turn_add)
open Wavecourse (force)
open Wavedial (turn_conj turn_zero)
open scoped ComplexConjugate InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The equation without time for two waves and the rest of the world.** `φ m n` is the state of the rest that belongs to `m` quanta of the first wave and `n` quanta of the second. The energy `h` of the rest appears through its law `R`: the condition says that `f m φ m n + g n φ m n + h φ m n` and what the two waves do to the rest add up to `E φ m n`. -/
structure Both (f g : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A B : W →L[ℂ] W) (E : ℝ) (φ : ℕ → ℕ → W) : Prop where
  one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1
  rule : ∀ (m n : ℕ) (s : ℝ), HasDerivAt (fun s => turn ((f * m + g * n - E) * s) • (R s).symm (φ m n)) (-Complex.I • turn ((f * m + g * n - E) * s) • (R s).symm (acts A (fun m => φ m n) m + acts B (φ m) n)) s

/-- **Schrödinger's equation** for the rest in two classical waves. The first one has the strength of `c` quanta and the phase `a` at the start, the second one the strength of `e` quanta and the phase `b`. -/
def Follows (f g : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A B : W →L[ℂ] W) (c e : ℕ) (a b : ℝ) (ψ : ℝ → W) : Prop :=
  ∀ t, HasDerivAt (fun t => (R t).symm (ψ t)) (-Complex.I • (R t).symm (force c A (a + f * t) (ψ t) + force e B (b + g * t) (ψ t))) t

/-- The state of the rest at the angles `α` and `β` of the two hands, without the factor for the chance. -/
noncomputable def pair (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) : W := view c L (fun m => view e M (φ m) β) α

/-- What the two waves do beyond the forces of two classical waves. -/
noncomputable def rests (c L e M : ℕ) (A B : W →L[ℂ] W) (φ : ℕ → ℕ → W) (α β : ℝ) : W :=
  rest c L A (fun m => view e M (φ m) β) α + rest e M B (fun n => view c L (fun m => φ m n) α) β

omit [CompleteSpace W] in
theorem pair_sum (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) : pair c L e M φ α β = ∑ m ∈ block c L, ∑ n ∈ block e M, turn (m * α + n * β) • φ m n := by
  rw [pair, view]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [view, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [smul_smul, ← turn_add, add_comm]

omit [CompleteSpace W] in
theorem pair_swap (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) : pair c L e M φ α β = pair e M c L (fun n m => φ m n) β α := by
  rw [pair_sum, pair_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by rw [add_comm ((m : ℝ) * α)]

theorem acts_view (e M : ℕ) (A : W →L[ℂ] W) (φ : ℕ → ℕ → W) (β : ℝ) (m : ℕ) : acts A (fun m => view e M (φ m) β) m = view e M (fun n => acts A (fun m => φ m n) m) β := by
  simp only [acts, view, map_sum, map_smul, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _

/-- **The interaction is the two forces and the rests.** This is exact. -/
theorem acts_pair (c L e M : ℕ) (A B : W →L[ℂ] W) (φ : ℕ → ℕ → W) (α β : ℝ) :
    pair c L e M (fun m n => acts A (fun m => φ m n) m + acts B (φ m) n) α β = force c A α (pair c L e M φ α β) + force e B β (pair c L e M φ α β) + rests c L e M A B φ α β := by
  have a : pair c L e M (fun m n => acts A (fun m => φ m n) m) α β = force c A α (pair c L e M φ α β) + rest c L A (fun m => view e M (φ m) β) α := by
    rw [rest, pair, pair, add_sub_cancel]
    congr 1
    exact funext fun m => (acts_view e M A φ β m).symm
  have b : pair c L e M (fun m n => acts B (φ m) n) α β = force e B β (pair c L e M φ α β) + rest e M B (fun n => view c L (fun m => φ m n) α) β := by
    rw [rest, pair_swap, pair_swap c L e M φ, pair, pair, add_sub_cancel]
    congr 1
    exact funext fun n => (acts_view c L B (fun n m => φ m n) α n).symm
  have s : pair c L e M (fun m n => acts A (fun m => φ m n) m + acts B (φ m) n) α β = pair c L e M (fun m n => acts A (fun m => φ m n) m) α β + pair c L e M (fun m n => acts B (φ m) n) α β := by
    simp only [pair_sum, smul_add, Finset.sum_add_distrib]
  rw [s, a, b, rests]
  abel

/-- **Schrödinger's equation along the common course of the hands**, with the rests. This is exact. -/
theorem pair_moves {f g E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (c L e M : ℕ) (a b t : ℝ) :
    HasDerivAt (fun s => (R s).symm (turn (-E * s) • pair c L e M φ (a + f * s) (b + g * s))) (-Complex.I • (R t).symm ((force c A (a + f * t) + force e B (b + g * t)) (turn (-E * t) • pair c L e M φ (a + f * t) (b + g * t)) + turn (-E * t) • rests c L e M A B φ (a + f * t) (b + g * t))) t := by
  have k : ∀ (χ : ℕ → ℕ → W) (s : ℝ), (R s).symm (turn (-E * s) • pair c L e M χ (a + f * s) (b + g * s)) = ∑ m ∈ block c L, ∑ n ∈ block e M, turn (m * a + n * b) • turn ((f * m + g * n - E) * s) • (R s).symm (χ m n) := fun χ s => by
    rw [map_smul, pair_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_smul, smul_smul, ← turn_add, ← turn_add]
    congr 2
    ring
  have j : (force c A (a + f * t) + force e B (b + g * t)) (turn (-E * t) • pair c L e M φ (a + f * t) (b + g * t)) + turn (-E * t) • rests c L e M A B φ (a + f * t) (b + g * t) = turn (-E * t) • pair c L e M (fun m n => acts A (fun m => φ m n) m + acts B (φ m) n) (a + f * t) (b + g * t) := by
    rw [acts_pair, map_smul, ContinuousLinearMap.add_apply, ← smul_add]
  rw [j, k, Finset.smul_sum]
  simp only [k φ]
  refine HasDerivAt.fun_sum fun m _ => ?_
  rw [Finset.smul_sum]
  refine HasDerivAt.fun_sum fun n _ => ?_
  rw [smul_comm (-Complex.I)]
  exact (st.rule m n t).const_smul _

theorem turn_all : Continuous turn := by
  unfold turn
  fun_prop

omit [CompleteSpace W] in
theorem view_all (c L : ℕ) {χ : ℝ → ℕ → W} (hχ : ∀ n, Continuous fun s => χ s n) {u : ℝ → ℝ} (hu : Continuous u) : Continuous fun s => view c L (χ s) (u s) :=
  continuous_finset_sum _ fun n _ => (turn_all.comp (continuous_const.mul hu)).smul (hχ n)

theorem force_all (c : ℝ) (A : W →L[ℂ] W) {u : ℝ → ℝ} (hu : Continuous u) : Continuous fun s => force c A (u s) :=
  continuous_const.smul (((turn_all.comp hu).smul continuous_const).add ((turn_all.comp hu.neg).smul continuous_const))

theorem rest_all (c L : ℕ) (A : W →L[ℂ] W) {χ : ℝ → ℕ → W} (hχ : ∀ n, Continuous fun s => χ s n) {u : ℝ → ℝ} (hu : Continuous u) : Continuous fun s => rest c L A (χ s) (u s) := by
  refine (view_all c L (fun n => ?_) hu).sub ((force_all c A hu).clm_apply (view_all c L hχ hu))
  exact (continuous_const.smul (A.continuous.comp (hχ _))).add (continuous_const.smul ((adjoint A).continuous.comp (hχ _)))

theorem rests_all (c L e M : ℕ) (A B : W →L[ℂ] W) (φ : ℕ → ℕ → W) (a b f g : ℝ) : Continuous fun s : ℝ => rests c L e M A B φ (a + f * s) (b + g * s) := by
  have u : ∀ x y : ℝ, Continuous fun s : ℝ => x + y * s := fun x y => by fun_prop
  have x : ∀ m, Continuous fun s : ℝ => view e M (φ m) (b + g * s) := fun m => view_all e M (χ := fun _ => φ m) (fun n => continuous_const) (u b g)
  have y : ∀ n, Continuous fun s : ℝ => view c L (fun m => φ m n) (a + f * s) := fun n => view_all c L (χ := fun _ m => φ m n) (fun m => continuous_const) (u a f)
  have p := rest_all c L A (χ := fun s m => view e M (φ m) (b + g * s)) x (u a f)
  have q := rest_all e M B (χ := fun s n => view c L (fun m => φ m n) (a + f * s)) y (u b g)
  exact p.add q

/-- **One history** for one place of the hands at the start. -/
theorem pair_history {f g E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (c L e M : ℕ) (a b : ℝ) :
    ∃ ψ : ℝ → W, ψ 0 = pair c L e M φ a b ∧ (∀ t, ‖ψ t‖ = ‖ψ 0‖) ∧ Follows f g R A B c e a b ψ ∧ ∀ t, 0 ≤ t → ‖turn (-E * t) • pair c L e M φ (a + f * t) (b + g * t) - ψ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖rests c L e M A B φ (a + f * s) (b + g * s)‖ := by
  have u : ∀ x y : ℝ, Continuous fun s : ℝ => x + y * s := fun x y => by fun_prop
  obtain ⟨N, hN⟩ := Lawstands.exists_law (U₀ := R) (K := fun t => force c A (a + f * t) + force e B (b + g * t)) law.cont (fun t => by rw [map_add, force_self, force_self]) fun v => ((force_all c A (u a f)).add (force_all e B (u b g))).clm_apply continuous_const
  refine ⟨fun t => N t (pair c L e M φ a b), (hN.start _).trans (law.start _), fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map], fun t => hN.moves _ t, fun t t0 => ?_⟩
  have tc : Continuous fun s => turn (-E * s) • rests c L e M A B φ (a + f * s) (b + g * s) := (Lawstands.turn_cont (-E)).smul (rests_all c L e M A B φ a b f g)
  have k := Coursetime.slip hN law.start (y := fun t => turn (-E * t) • pair c L e M φ (a + f * t) (b + g * t)) (ρ := fun t => turn (-E * t) • rests c L e M A B φ (a + f * t) (b + g * t)) (fun t => pair_moves st c L e M a b t) t0 (tc.norm.intervalIntegrable _ _)
  simp only [mul_zero, add_zero, turn_zero, one_smul, norm_smul, turn_norm, one_mul] at k
  exact k

/-- The state after the hand of the wave has been turned by `θ`. -/
noncomputable def spun (θ : ℝ) (χ : ℕ → W) (n : ℕ) : W := turn (n * θ) • χ n

omit [CompleteSpace W] in
theorem spun_norm (θ : ℝ) (χ : ℕ → W) (n : ℕ) : ‖spun θ χ n‖ = ‖χ n‖ := by rw [spun, norm_smul, turn_norm, one_mul]

omit [CompleteSpace W] in
theorem spun_view (c L : ℕ) (θ x : ℝ) (χ : ℕ → W) : view c L (spun θ χ) x = view c L χ (x + θ) :=
  Finset.sum_congr rfl fun n _ => by rw [spun, smul_smul, ← turn_add, mul_add, add_comm]

theorem spun_acts (θ : ℝ) (A : W →L[ℂ] W) (χ : ℕ → W) : acts (turn θ • A) (spun θ χ) = spun θ (acts A χ) := funext fun n => by
  have t : ∀ n : ℕ, turn ((n + 1 : ℕ) * θ) = turn θ * turn (n * θ) := fun n => by
    rw [← turn_add]
    congr 1
    push_cast
    ring
  have b : turn (-θ) * turn θ = 1 := by rw [← turn_add, add_neg_cancel, turn_zero]
  have down : adjoint (turn θ • A) (spun θ χ (n + 1)) = turn (n * θ) • adjoint A (χ (n + 1)) := by
    rw [LinearIsometryEquiv.map_smulₛₗ, turn_conj, ContinuousLinearMap.smul_apply, spun, map_smul, smul_smul, t, ← mul_assoc, b, one_mul]
  rcases n with _ | n
  · show (√((0 : ℕ) : ℝ) : ℂ) • (turn θ • A) (spun θ χ (0 - 1)) + (√(((0 : ℕ) : ℝ) + 1) : ℂ) • adjoint (turn θ • A) (spun θ χ (0 + 1)) = turn ((0 : ℕ) * θ) • ((√((0 : ℕ) : ℝ) : ℂ) • A (χ (0 - 1)) + (√(((0 : ℕ) : ℝ) + 1) : ℂ) • adjoint A (χ (0 + 1)))
    rw [down, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, zero_smul, zero_add, smul_comm]
    simp only [zero_add]
  · have up : (turn θ • A) (spun θ χ (n + 1 - 1)) = turn ((n + 1 : ℕ) * θ) • A (χ (n + 1 - 1)) := by
      rw [ContinuousLinearMap.smul_apply, spun, map_smul, smul_smul, add_tsub_cancel_right, t]
    rw [acts, down, up, spun, acts, smul_add, smul_comm (turn _), smul_comm (turn _)]

theorem spun_rest (c L : ℕ) (A : W →L[ℂ] W) (χ : ℕ → W) (x θ : ℝ) : rest c L (turn θ • A) (spun θ χ) x = rest c L A χ (x + θ) := by
  have f : force c (turn θ • A) x = force c A (x + θ) := by
    rw [force, force, LinearIsometryEquiv.map_smulₛₗ, turn_conj, smul_smul, smul_smul, ← turn_add, ← turn_add, ← neg_add, add_comm θ]
  rw [rest, rest, spun_acts, spun_view, spun_view, f]

theorem rest_scale (c L : ℕ) (A : W →L[ℂ] W) (χ : ℕ → W) (x : ℝ) (u : ℂ) : rest c L A (fun n => u • χ n) x = u • rest c L A χ x := by
  have v : ∀ χ : ℕ → W, view c L (fun n => u • χ n) x = u • view c L χ x := fun χ => by
    rw [view, view, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _
  have a : acts A (fun n => u • χ n) = fun n => u • acts A χ n := funext fun n => by
    simp only [acts, map_smul, smul_add]
    rw [smul_comm u, smul_comm u]
  rw [rest, rest, a, v, v, map_smul, smul_sub]

/-- **The rests at all marks of one wave together**, for marks that are turned by any angle. -/
theorem rest_marks {c L : ℕ} (L0 : 0 < L) (A : W →L[ℂ] W) (χ : ℕ → W) (θ : ℝ) :
    ∑ p ∈ Finset.range L, ‖(((√(L : ℝ))⁻¹ : ℝ) : ℂ) • rest c L A χ (angle L p + θ)‖ ^ 2 ≤ 4 * (‖A‖ ^ 2 * (2 * L * ∑ n ∈ block c L, ‖χ n‖ ^ 2 + loss χ c + loss χ (c + L))) := by
  have k := beyond_small (c := c) L0 (turn θ • A) (spun θ χ)
  have n : ‖turn θ • A‖ = ‖A‖ := by rw [norm_smul, turn_norm, one_mul]
  simp only [loss, spun_norm, n] at k ⊢
  refine (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)).trans k
  rw [beyond, left_view, left_view, map_smul, ← smul_sub, ← spun_rest]
  rfl

omit [CompleteSpace W] in
/-- The marks of a wave see all of its block, also if they are turned. -/
theorem marks_whole (e M : ℕ) (χ : ℕ → W) (θ : ℝ) : ∑ q ∈ Finset.range M, ‖(((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M χ (angle M q + θ)‖ ^ 2 = ∑ n ∈ block e M, ‖χ n‖ ^ 2 := by
  have k := whole e M (spun θ χ)
  simp only [spun_norm] at k
  rw [← k]
  exact Finset.sum_congr rfl fun q _ => by rw [left_view, spun_view]

/-- The rests of one wave at all marks of both waves together, for one block of each. -/
theorem one_side {c L e M : ℕ} (L0 : 0 < L) (A : W →L[ℂ] W) (φ : ℕ → ℕ → W) (α β : ℝ) :
    ∑ q ∈ Finset.range M, ∑ p ∈ Finset.range L, ‖(((√(L : ℝ))⁻¹ : ℝ) : ℂ) • (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • rest c L A (fun m => view e M (φ m) (angle M q + β)) (angle L p + α)‖ ^ 2 ≤
      4 * (‖A‖ ^ 2 * ∑ n ∈ block e M, (2 * L * ∑ m ∈ block c L, ‖φ m n‖ ^ 2 + loss (fun m => φ m n) c + loss (fun m => φ m n) (c + L))) := by
  have k : ∀ q, ∑ p ∈ Finset.range L, ‖(((√(L : ℝ))⁻¹ : ℝ) : ℂ) • (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • rest c L A (fun m => view e M (φ m) (angle M q + β)) (angle L p + α)‖ ^ 2 ≤ 4 * (‖A‖ ^ 2 * (2 * L * ∑ m ∈ block c L, ‖(((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)‖ ^ 2 + loss (fun m => (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)) c + loss (fun m => (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)) (c + L))) := fun q => by
    have h : ∀ p, (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • rest c L A (fun m => view e M (φ m) (angle M q + β)) (angle L p + α) = rest c L A (fun m => (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)) (angle L p + α) := fun p => (rest_scale c L A _ _ _).symm
    simp only [h]
    exact rest_marks L0 A (fun m => (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)) α
  refine (Finset.sum_le_sum fun q _ => k q).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  have l : ∀ x, ∑ q ∈ Finset.range M, loss (fun m => (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • view e M (φ m) (angle M q + β)) x = ∑ n ∈ block e M, loss (fun m => φ m n) x := fun x => by
    simp only [loss, ← Finset.mul_sum, Finset.sum_add_distrib, marks_whole]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, l, l, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := block e M)]
  simp only [marks_whole]

/-- The share of each number of quanta of the first wave, whatever the second wave shows. -/
noncomputable def side (φ : ℕ → ℕ → W) (m : ℕ) : ℂ := (√(∑' n, ‖φ m n‖ ^ 2) : ℝ)

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem side_sq (φ : ℕ → ℕ → W) (m : ℕ) : ‖side φ m‖ ^ 2 = ∑' n, ‖φ m n‖ ^ 2 := by
  have z : 0 ≤ ∑' n, ‖φ m n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
  rw [side, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt z]

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem side_one {φ : ℕ → ℕ → W} (one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1) : HasSum (fun m => ‖side φ m‖ ^ 2) 1 :=
  one.prod_fiberwise fun m => by rw [side_sq]; exact (one.summable.prod_factor m).hasSum

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem side_mean {φ : ℕ → ℕ → W} (one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1) {T : ℝ} (mean : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) T) : HasSum (fun m : ℕ => ((m : ℝ) + 1) * ‖side φ m‖ ^ 2) T :=
  mean.prod_fiberwise fun m => by rw [side_sq]; exact (one.summable.prod_factor m).hasSum.mul_left _

/-- **The rests of one wave at all marks of both waves, in all blocks.** -/
theorem all_side {φ : ℕ → ℕ → W} (one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1) (A : W →L[ℂ] W) {s L s' M : ℕ} (s0 : 0 < s) (sL : s ≤ L) {X : ℝ} (cut : ∀ I, ∑ i ∈ Finset.range I, loss (side φ) (start s L (i + 1)) ≤ X) (I J : ℕ) (α β : ℝ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ q ∈ Finset.range (size s' M j), ∑ p ∈ Finset.range (size s L i), ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rest (start s L i) (size s L i) A (fun m => view (start s' M j) (size s' M j) (φ m) (angle (size s' M j) q + β)) (angle (size s L i) p + α)‖ ^ 2 ≤ 8 * ‖A‖ ^ 2 * (L + X) := by
  have sz : ∀ i, 0 < size s L i := fun i => by cases i <;> simp only [size] <;> omega
  have below : ∀ (N m : ℕ), ∑ n ∈ Finset.range N, ‖φ m n‖ ^ 2 ≤ ‖side φ m‖ ^ 2 := fun N m => by
    rw [side_sq]
    exact (one.summable.prod_factor m).sum_le_tsum _ fun n _ => sq_nonneg _
  have each : ∀ i, ∑ j ∈ Finset.range J, ∑ q ∈ Finset.range (size s' M j), ∑ p ∈ Finset.range (size s L i), ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rest (start s L i) (size s L i) A (fun m => view (start s' M j) (size s' M j) (φ m) (angle (size s' M j) q + β)) (angle (size s L i) p + α)‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 * (2 * size s L i * ∑ m ∈ block (start s L i) (size s L i), ‖side φ m‖ ^ 2 + loss (side φ) (start s L i) + loss (side φ) (start s L i + size s L i)) := fun i => by
    refine (Finset.sum_le_sum fun j _ => one_side (sz i) A φ α β).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, blocks_sum, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have l : ∀ x, ∑ n ∈ Finset.range (start s' M J), loss (fun m => φ m n) x ≤ loss (side φ) x := fun x => by
      simp only [loss, ← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (below _ _) (below _ _)) (Nat.cast_nonneg x)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ?_ (l _)) (l _)
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => below _ _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (blocks_small (side_one one) sL cut I) (by positivity : 0 ≤ 4 * ‖A‖ ^ 2)
  linarith

/-- **The state in which the rest is left** if the hands of the two waves are found at the angles `α` and `β`, in the blocks that begin with `c` and `e`. Its square is the chance of this answer. -/
noncomputable def shown (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) : W := (((√(L : ℝ))⁻¹ : ℝ) : ℂ) • (((√(M : ℝ))⁻¹ : ℝ) : ℂ) • pair c L e M φ α β

/-- **All rests of both waves together**, at all marks that are turned by `α` and `β`. -/
theorem all_sides {φ : ℕ → ℕ → W} (one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1) (A B : W →L[ℂ] W) {s L s' M : ℕ} (s0 : 0 < s) (sL : s ≤ L) (s0' : 0 < s') (sM : s' ≤ M) {X Y : ℝ} (cut : ∀ I, ∑ i ∈ Finset.range I, loss (side φ) (start s L (i + 1)) ≤ X) (cut' : ∀ I, ∑ i ∈ Finset.range I, loss (side fun n m => φ m n) (start s' M (i + 1)) ≤ Y) (I J : ℕ) (α β : ℝ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rests (start s L i) (size s L i) (start s' M j) (size s' M j) A B φ (angle (size s L i) p + α) (angle (size s' M j) q + β)‖ ^ 2 ≤ 16 * (‖A‖ ^ 2 * (L + X) + ‖B‖ ^ 2 * (M + Y)) := by
  have one' : HasSum (fun p : ℕ × ℕ => ‖φ p.2 p.1‖ ^ 2) 1 := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr one
  have a := all_side one A s0 sL cut I J α β (s' := s') (M := M)
  have b := all_side (φ := fun n m => φ m n) one' B s0' sM cut' J I β α (s' := s) (M := L)
  rw [Finset.sum_comm] at b
  have sq : ∀ x y : W, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have k : ∀ i j p q, ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rests (start s L i) (size s L i) (start s' M j) (size s' M j) A B φ (angle (size s L i) p + α) (angle (size s' M j) q + β)‖ ^ 2 ≤ 2 * ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rest (start s L i) (size s L i) A (fun m => view (start s' M j) (size s' M j) (φ m) (angle (size s' M j) q + β)) (angle (size s L i) p + α)‖ ^ 2 + 2 * ‖(((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • rest (start s' M j) (size s' M j) B (fun n => view (start s L i) (size s L i) (fun m => φ m n) (angle (size s L i) p + α)) (angle (size s' M j) q + β)‖ ^ 2 := fun i j p q => by
    rw [rests, smul_add, smul_add, smul_comm (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) (((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) (rest (start s' M j) _ _ _ _)]
    exact sq _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => k i j p q).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have c : ∀ i j, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rest (start s L i) (size s L i) A (fun m => view (start s' M j) (size s' M j) (φ m) (angle (size s' M j) q + β)) (angle (size s L i) p + α)‖ ^ 2 = ∑ q ∈ Finset.range (size s' M j), ∑ p ∈ Finset.range (size s L i), ‖(((√(size s L i : ℝ))⁻¹ : ℝ) : ℂ) • (((√(size s' M j : ℝ))⁻¹ : ℝ) : ℂ) • rest (start s L i) (size s L i) A (fun m => view (start s' M j) (size s' M j) (φ m) (angle (size s' M j) q + β)) (angle (size s L i) p + α)‖ ^ 2 := fun i j => Finset.sum_comm
  simp only [c]
  linarith

#print axioms pair_sum
#print axioms pair_swap
#print axioms acts_view
#print axioms acts_pair
#print axioms pair_moves
#print axioms turn_all
#print axioms view_all
#print axioms force_all
#print axioms rest_all
#print axioms rests_all
#print axioms pair_history
#print axioms spun_norm
#print axioms spun_view
#print axioms spun_acts
#print axioms spun_rest
#print axioms rest_scale
#print axioms rest_marks
#print axioms marks_whole
#print axioms one_side
#print axioms side_sq
#print axioms side_one
#print axioms side_mean
#print axioms all_side
#print axioms all_sides
end Commonhands
