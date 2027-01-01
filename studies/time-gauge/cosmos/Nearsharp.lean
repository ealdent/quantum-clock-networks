import Sharptotal

/- **If the total energy of clock and rest is nearly sharp, the clock tells the time nearly.**

`Sharptotal` needs a sharp energy of clock and rest together. No state that is made in a laboratory has one. Here the energy may be spread.

**What is proved.** Take any state `w` of clock and rest, for example the state of the universe at one place of sizes and fields. Let `E` be any number, and let `‖(H - E) w‖` be the spread of the energy `H` of clock and rest around it.
1. `near_law`: move the mark by the time `u`. The rest at the new mark is the rest at the old mark, moved on by its own energy for the time `u`. Added up over all `m` marks of the clock, the squares of the errors are at most `(|u| ‖(H - E) w‖)²`. The squares of the rests themselves add up to `‖w‖²` (`Clockinside.marks`).
2. `near_answers`: for every question about the rest the answers at all marks together differ from this law by at most `2 |u| ‖(H - E) w‖ ‖w‖`.
3. `spread_solves`: in the state of a universe the spread `(H - E) Ψ` is itself a state of this universe, if the energy of the matter does not mix different energies of clock and rest. So its start is known if the start of `Ψ` is known.

So the law holds as long as the time is short against one over the spread of the total energy at this place. No history, no large `K` and no clock that was set is needed for this.

**What this does not show.** The bound is useful only if the spread is small. For a clock that was set at one size it is large, and then the law comes from the histories (`Clockticks`). Nothing is said about how the spread changes from place to place, except that it obeys the equation of the universe. -/
namespace Nearsharp
open scoped InnerProductSpace
open MeasureTheory Set Function Clockbeside Clockinside Everyfield Mostof Fieldexists Fieldwaves Nohistory
open OneTime (turn)

section rest
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {g : Y →L[ℂ] Y}

/-- The energy of the rest does not change while the rest moves by it. -/
theorem same_energy (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (x : Y) (t : ℝ) : g ((own g self).go t x) = (own g self).go t (g x) := by
  have sa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self
  have d : ∀ t, HasDerivAt (fun t => g ((own g self).go t x)) (-Complex.I • g (g ((own g self).go t x))) t := fun t =>
    ((g.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (Followed.driven_moves g sa x t)).congr_deriv (by show g (-Complex.I • g _) = _; rw [map_smul]; rfl)
  have h := Followed.driven_one g sa d t
  rw [(own g self).zero] at h
  exact h

omit [CompleteSpace Y] in
theorem turn_moves (μ s : ℝ) : HasDerivAt (fun s : ℝ => turn (μ * s)) (turn (μ * s) * (μ * Complex.I)) s := by
  have a : HasDerivAt (fun s : ℝ => ((μ * s : ℝ) : ℂ) * Complex.I) (μ * Complex.I) s := by
    have h := (((hasDerivAt_id s).const_mul μ).ofReal_comp).mul_const Complex.I
    simpa using h
  exact a.cexp

/-- The slope of a phase times the movement backward. -/
theorem both_move (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (w : Y) (μ s : ℝ) : HasDerivAt (fun s : ℝ => turn (μ * s) • (own g self).go (-s) w) ((turn (μ * s) * Complex.I) • (own g self).go (-s) (g w + (μ : ℂ) • w)) s := by
  have sa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self
  have dg : HasDerivAt (fun s => (own g self).go (-s) w) (Complex.I • g ((own g self).go (-s) w)) s := by
    have h := (Followed.driven_moves g sa w (-s)).scomp s (hasDerivAt_neg s)
    refine h.congr_deriv ?_
    rw [neg_smul, one_smul, neg_smul, neg_neg]
    rfl
  refine ((turn_moves μ s).smul dg).congr_deriv ?_
  rw [map_add, map_smul, ← same_energy self, smul_add, smul_smul, smul_smul]
  congr 2
  ring

/-- **A phase instead of the movement.** If `w` has nearly the energy `-μ`, then its movement is nearly a phase. -/
theorem drift (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (w : Y) (μ u : ℝ) : ‖turn (μ * u) • w - (own g self).go u w‖ ≤ |u| * ‖g w + (μ : ℂ) • w‖ := by
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖g w + (μ : ℂ) • w‖) (s := univ) (x := (0 : ℝ)) (y := u) (fun s _ => (both_move self w μ s).hasDerivWithinAt) (fun s _ => by rw [norm_smul, norm_mul, OneTime.turn_norm, Complex.norm_I, one_mul, one_mul, LinearIsometry.norm_map]) convex_univ (mem_univ _) (mem_univ _)
  have e : turn (μ * u) • w - (own g self).go u w = (own g self).go u (turn (μ * u) • (own g self).go (-u) w - turn (μ * 0) • (own g self).go (-0) w) := by
    have z : turn (μ * 0) = 1 := by simp [turn]
    rw [map_sub, map_smul, (own g self).back, neg_zero, (own g self).zero, z, one_smul]
  rw [e, LinearIsometry.norm_map]
  refine b.trans (le_of_eq ?_)
  rw [sub_zero, Real.norm_eq_abs, mul_comm]
end rest

section clock
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω : ℝ} {g : Y →L[ℂ] Y}

/-- What is left at each level of the clock if the mark is moved by `u` and the rest is moved back. -/
noncomputable def left (m : ℕ) (ω : ℝ) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (E u : ℝ) (w : Both m Y) : Both m Y := WithLp.toLp 2 fun k => turn (E * u) • (turn ((ω * (k : ℕ) - E) * u) • w k - (own g self).go u (w k))

theorem left_hand (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (E b u : ℝ) (w : Both m Y) : hand Y m ω b (left m ω self E u w) = hand Y m ω (b + u) w - turn (E * u) • (own g self).go u (hand Y m ω b w) := by
  have at' : ∀ k : Fin m, left m ω self E u w k = turn (E * u) • (turn ((ω * (k : ℕ) - E) * u) • w k - (own g self).go u (w k)) := fun _ => rfl
  rw [hand_at, hand_at, hand_at, map_smul, map_sum, smul_comm (turn (E * u)), ← smul_sub]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [at', map_smul, smul_sub, smul_sub, smul_smul (turn (E * u)), ← OneTime.turn_add, smul_smul (turn (ω * (k : ℕ) * b)), ← OneTime.turn_add, smul_comm (turn (E * u))]
  congr 3
  ring

/-- It is at most the time times the spread of the energy. -/
theorem left_le (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (E u : ℝ) (w : Both m Y) : ‖left m ω self E u w‖ ≤ |u| * ‖joint m g ω w - (E : ℂ) • w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have at' : left m ω self E u w k = turn (E * u) • (turn ((ω * (k : ℕ) - E) * u) • w k - (own g self).go u (w k)) := rfl
  have e : (joint m g ω w - (E : ℂ) • w) k = g (w k) + ((ω * (k : ℕ) - E : ℝ) : ℂ) • w k := by
    have h : (joint m g ω w - (E : ℂ) • w) k = g (w k) + ((ω * (k : ℕ) : ℝ) : ℂ) • w k - (E : ℂ) • w k := rfl
    rw [h, Complex.ofReal_sub, sub_smul, add_sub_assoc]
  rw [at', e, norm_smul, OneTime.turn_norm, one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (drift self (w k) _ u) 2

/-- **The law in the reading of the clock, if the energy is nearly sharp.** Move the mark by the time `u`, and the rest by its own energy for the same time. At `m` evenly spaced marks the squares of the differences add up to at most the square of the time times the spread of the energy of clock and rest around `E`. One can begin at any mark `a`. -/
theorem near_law (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (E a u : ℝ) (w : Both m Y) :
    ∑ j : Fin m, ‖hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω) + u) w - turn (E * u) • (own g self).go u (hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω)) w)‖ ^ 2 ≤ (|u| * ‖joint m g ω w - (E : ℂ) • w‖) ^ 2 := by
  have h := marks m0 ω0 a (left m ω self E u w)
  simp only [left_hand] at h
  rw [h]
  exact pow_le_pow_left₀ (norm_nonneg _) (left_le self E u w) 2

/-- **The answers.** For every question `B` about the rest with answers of at most `1`, the answers at all marks together differ from the law by at most `2 |u|` times the spread times the length of the state. -/
theorem near_answers (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (E a u : ℝ) (w : Both m Y) {B : Y →L[ℂ] Y} (hB : ‖B‖ ≤ 1) :
    ∑ j : Fin m, ‖⟪hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω) + u) w, B (hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω) + u) w)⟫_ℂ - ⟪(own g self).go u (hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω)) w), B ((own g self).go u (hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω)) w))⟫_ℂ‖ ≤ 2 * (|u| * ‖joint m g ω w - (E : ℂ) • w‖) * ‖w‖ := by
  obtain ⟨b, hb⟩ : ∃ b : Fin m → ℝ, ∀ j, b j = a + 2 * Real.pi * (j : ℕ) / (m * ω) := ⟨_, fun _ => rfl⟩
  have near := near_law m0 ω0 self E a u w
  have n₁ := marks m0 ω0 (a + u) w
  have n₂ := marks m0 ω0 a w
  simp only [add_right_comm a u] at n₁
  simp only [← hb] at near n₁ n₂ ⊢
  obtain ⟨x, hx⟩ : ∃ x : Fin m → Y, ∀ j, x j = hand Y m ω (b j + u) w := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin m → Y, ∀ j, y j = (own g self).go u (hand Y m ω (b j) w) := ⟨_, fun _ => rfl⟩
  have n₃ : ∑ j, ‖y j‖ ^ 2 = ‖w‖ ^ 2 := by rw [← n₂]; exact Finset.sum_congr rfl fun j _ => by rw [hy, LinearIsometry.norm_map]
  simp only [← hx, ← hy] at near n₁ ⊢
  have one : ∀ j, ‖⟪x j, B (x j)⟫_ℂ - ⟪y j, B (y j)⟫_ℂ‖ ≤ ‖x j - turn (E * u) • y j‖ * ‖x j‖ + ‖x j - turn (E * u) • y j‖ * ‖y j‖ := fun j => by
    have t1 : ‖turn (E * u)‖ = 1 := OneTime.turn_norm _
    have same : ⟪y j, B (y j)⟫_ℂ = ⟪turn (E * u) • y j, B (turn (E * u) • y j)⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, t1]
      simp
    have s : ⟪x j, B (x j)⟫_ℂ - ⟪turn (E * u) • y j, B (turn (E * u) • y j)⟫_ℂ = ⟪x j - turn (E * u) • y j, B (x j)⟫_ℂ + ⟪turn (E * u) • y j, B (x j - turn (E * u) • y j)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have bB : ∀ z, ‖B z‖ ≤ ‖z‖ := fun z => (B.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hB)
    rw [same, s]
    refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bB _) (norm_nonneg _))) ((norm_inner_le_norm _ _).trans ?_))
    rw [norm_smul, t1, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (bB _) (norm_nonneg _)
  have cs : ∀ z : Fin m → Y, ∑ j, ‖z j‖ ^ 2 = ‖w‖ ^ 2 → ∑ j, ‖x j - turn (E * u) • y j‖ * ‖z j‖ ≤ (|u| * ‖joint m g ω w - (E : ℂ) • w‖) * ‖w‖ := fun z hz => by
    refine le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
    rw [hz, mul_pow]
    exact mul_le_mul_of_nonneg_right near (by positivity)
  calc _ ≤ ∑ j, (‖x j - turn (E * u) • y j‖ * ‖x j‖ + ‖x j - turn (E * u) • y j‖ * ‖y j‖) := Finset.sum_le_sum fun j _ => one j
    _ ≤ (|u| * ‖joint m g ω w - (E : ℂ) • w‖) * ‖w‖ + (|u| * ‖joint m g ω w - (E : ℂ) • w‖) * ‖w‖ := by rw [Finset.sum_add_distrib]; exact add_le_add (cs x n₁) (cs y n₃)
    _ = _ := by ring
end clock

section state
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ} {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {h : ℝ → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- **The spread of the energy is itself a state of the universe.** `H` is an energy that commutes with the energy of the matter at every size. -/
theorem spread_solves (K0 : K ≠ 0) {H : W →L[ℂ] W} (comm : ∀ a w, h a (H w) = H (h a w)) (E : ℝ) (so : Strongweak.Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂) :
    Strongweak.Solves univ K metric 0 0 0 0 V (content h) (fun q => H (Ψ q) - (E : ℂ) • Ψ q) (fun i q => H (Ψ₁ i q) - (E : ℂ) • Ψ₁ i q) fun i j q => H (Ψ₂ i j q) - (E : ℂ) • Ψ₂ i j q :=
  Sharptotal.image_solves K0 (H - (E : ℂ) • ContinuousLinearMap.id ℂ W) (fun a w => by
    have hA : ∀ w, (H - (E : ℂ) • ContinuousLinearMap.id ℂ W) w = H w - (E : ℂ) • w := fun _ => rfl
    rw [hA, hA, map_sub, comm, map_smul]) so
end state

#print axioms same_energy
#print axioms turn_moves
#print axioms both_move
#print axioms drift
#print axioms left_hand
#print axioms left_le
#print axioms near_law
#print axioms near_answers
#print axioms spread_solves
end Nearsharp
