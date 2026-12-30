import Mostly

/- **Gravity between clocks and a universe without change.** A clock can only run if its energy is uncertain. The total energy is fixed, so it is then undecided which of the clocks has the quantum of energy. Energy has weight. If a quantum moves from one clock to another, its distance to all other quanta changes, and so does the energy of gravity. So the two possibilities do not have the same energy, unless the places are special. On this page the clocks have two levels, and the energy `F s` depends in any way on the set `s` of the clocks that are in the upper level. There may be anything else in the universe, with any energy operator `h` of its own. -/
namespace Drifts
open scoped InnerProductSpace ComplexConjugate
open Accord

variable {N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The states of `N` clocks with two levels each, together with everything else. -/
abbrev World (N : ℕ) (W : Type*) := PiLp 2 fun _ : Finset (Fin N) => W

/-- The hand of clock `i`. -/
noncomputable def hand (i : Fin N) : World N W →L[ℂ] World N W :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => WithLp.toLp 2 fun s => if i ∈ s then 0 else Ψ (insert i s)
      map_add' := fun Ψ Φ => by ext s; by_cases h : i ∈ s <;> simp [h]
      map_smul' := fun c Ψ => by ext s; by_cases h : i ∈ s <;> simp [h] } 1 fun Ψ => by
    rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    show ∑ s, ‖(if i ∈ s then 0 else Ψ (insert i s) : W)‖ ^ 2 ≤ _
    calc _ = ∑ s ∈ Finset.univ.filter (fun s => i ∉ s), ‖Ψ (insert i s)‖ ^ 2 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun s _ => by by_cases h : i ∈ s <;> simp [h]
      _ = ∑ s ∈ Finset.univ.filter (fun s => i ∈ s), ‖Ψ s‖ ^ 2 := by
          refine Finset.sum_bij' (fun s _ => insert i s) (fun s _ => s.erase i) ?_ ?_ ?_ ?_ ?_
          · intro s _; simp
          · intro s _; simp
          · intro s hs; exact Finset.erase_insert (by simpa using hs)
          · intro s hs; exact Finset.insert_erase (by simpa using hs)
          · intro s _; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity

theorem hand_apply (i : Fin N) (Ψ : World N W) (s : Finset (Fin N)) : hand i Ψ s = if i ∈ s then 0 else Ψ (insert i s) := rfl

theorem hand_small (i : Fin N) : ‖(hand i : World N W →L[ℂ] World N W)‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- What is left when the energy `E` is taken from the energy of the clocks and of everything else. It is zero in a universe without change. -/
noncomputable def rest (F : Finset (Fin N) → ℝ) (h : W →ₗ[ℂ] W) (E : ℝ) (Ψ : World N W) : World N W := WithLp.toLp 2 fun s => ((F s - E : ℝ) : ℂ) • Ψ s + h (Ψ s)

theorem rest_apply (F : Finset (Fin N) → ℝ) (h : W →ₗ[ℂ] W) (E : ℝ) (Ψ : World N W) (s : Finset (Fin N)) : rest F h E Ψ s = ((F s - E : ℝ) : ℂ) • Ψ s + h (Ψ s) := rfl

/-- For two sets of clocks, the difference of the energies times the overlap is what the total energy fails to be fixed. -/
theorem overlap {F : Finset (Fin N) → ℝ} {h : W →ₗ[ℂ] W} (hh : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (E : ℝ) (Ψ : World N W) (s t : Finset (Fin N)) :
    ((F s - F t : ℝ) : ℂ) * ⟪Ψ s, Ψ t⟫_ℂ = ⟪rest F h E Ψ s, Ψ t⟫_ℂ - ⟪Ψ s, rest F h E Ψ t⟫_ℂ := by
  rw [rest_apply, rest_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hh, Complex.conj_ofReal]
  push_cast
  ring

theorem hands (i j : Fin N) (Ψ : World N W) : ⟪hand i Ψ, hand j Ψ⟫_ℂ = ∑ u ∈ Finset.univ.filter (fun u => i ∉ u ∧ j ∉ u), ⟪Ψ (insert i u), Ψ (insert j u)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hand_apply, hand_apply]
  by_cases a : i ∈ u <;> by_cases b : j ∈ u <;> simp [a, b]

omit [InnerProductSpace ℂ W] in
/-- The part of a sum over sets that belongs to the sets with `i`. -/
theorem part (i : Fin N) (Φ : World N W) (T : Finset (Finset (Fin N))) (hT : ∀ u ∈ T, i ∉ u) : ∑ u ∈ T, ‖Φ (insert i u)‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have inj : Set.InjOn (fun u : Finset (Fin N) => insert i u) T := fun u hu v hv e => by
    have := congrArg (fun s => s.erase i) e
    simpa [Finset.erase_insert (hT u hu), Finset.erase_insert (hT v hv)] using this
  rw [← Finset.sum_image (f := fun s => ‖Φ s‖ ^ 2) inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- **Two clocks agree only as far as the total energy is uncertain.** Let `Δ` be the least change of the energy if a quantum moves from clock `j` to clock `i`. Then the agreement of the two clocks is at most `2 κ / Δ`, where `κ` is the uncertainty of the total energy. So the universe has to change within a time of about `1 / Δ`. -/
theorem price {F : Finset (Fin N) → ℝ} {h : W →ₗ[ℂ] W} (hh : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (E : ℝ) {Ψ : World N W} {i j : Fin N} {Δ : ℝ} (hΔ : 0 < Δ)
    (gap : ∀ u, i ∉ u → j ∉ u → Ψ (insert i u) ≠ 0 → Ψ (insert j u) ≠ 0 → Δ ≤ |F (insert i u) - F (insert j u)|) :
    ‖⟪hand i Ψ, hand j Ψ⟫_ℂ‖ ≤ 2 * (‖rest F h E Ψ‖ * ‖Ψ‖) / Δ := by
  set T := Finset.univ.filter fun u : Finset (Fin N) => i ∉ u ∧ j ∉ u with hT
  set r := rest F h E Ψ with hr
  have ti : ∀ u ∈ T, i ∉ u := fun u hu => (Finset.mem_filter.mp hu).2.1
  have tj : ∀ u ∈ T, j ∉ u := fun u hu => (Finset.mem_filter.mp hu).2.2
  have one : ∀ u ∈ T, Δ * ‖⟪Ψ (insert i u), Ψ (insert j u)⟫_ℂ‖ ≤ ‖r (insert i u)‖ * ‖Ψ (insert j u)‖ + ‖Ψ (insert i u)‖ * ‖r (insert j u)‖ := fun u hu => by
    by_cases a : Ψ (insert i u) = 0
    · rw [a, inner_zero_left, norm_zero, mul_zero]; positivity
    by_cases b : Ψ (insert j u) = 0
    · rw [b, inner_zero_right, norm_zero, mul_zero]; positivity
    calc Δ * ‖⟪Ψ (insert i u), Ψ (insert j u)⟫_ℂ‖ ≤ |F (insert i u) - F (insert j u)| * ‖⟪Ψ (insert i u), Ψ (insert j u)⟫_ℂ‖ := by
          gcongr
          exact gap u (ti u hu) (tj u hu) a b
      _ = ‖⟪r (insert i u), Ψ (insert j u)⟫_ℂ - ⟪Ψ (insert i u), r (insert j u)⟫_ℂ‖ := by
          rw [← overlap hh, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  have cs : ∀ (Φ Θ : World N W) (k l : Fin N), (∀ u ∈ T, k ∉ u) → (∀ u ∈ T, l ∉ u) → ∑ u ∈ T, ‖Φ (insert k u)‖ * ‖Θ (insert l u)‖ ≤ ‖Φ‖ * ‖Θ‖ := fun Φ Θ k l hk hl => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt T _ _).trans ?_
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, part k Φ T hk⟩) (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, part l Θ T hl⟩) (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [le_div_iff₀ hΔ, mul_comm, hands i j]
  calc Δ * ‖∑ u ∈ T, ⟪Ψ (insert i u), Ψ (insert j u)⟫_ℂ‖ ≤ ∑ u ∈ T, Δ * ‖⟪Ψ (insert i u), Ψ (insert j u)⟫_ℂ‖ := by
        rw [← Finset.mul_sum]
        gcongr
        exact norm_sum_le _ _
    _ ≤ ∑ u ∈ T, (‖r (insert i u)‖ * ‖Ψ (insert j u)‖ + ‖Ψ (insert i u)‖ * ‖r (insert j u)‖) := Finset.sum_le_sum one
    _ ≤ ‖r‖ * ‖Ψ‖ + ‖Ψ‖ * ‖r‖ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (cs r Ψ i j ti tj) (cs Ψ r i j ti tj)
    _ = _ := by ring

/-- **In a universe without any change, such clocks have no time in common.** If each move of a quantum from one clock to another changes the energy, then no two clocks agree. -/
theorem nothing {F : Finset (Fin N) → ℝ} {h : W →ₗ[ℂ] W} (hh : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) {E : ℝ} {Ψ : World N W} (still : rest F h E Ψ = 0)
    (differ : ∀ i j u, i ≠ j → i ∉ u → j ∉ u → Ψ (insert i u) ≠ 0 → Ψ (insert j u) ≠ 0 → F (insert i u) ≠ F (insert j u)) {i j : Fin N} (hij : i ≠ j) : ⟪hand i Ψ, hand j Ψ⟫_ℂ = 0 := by
  rw [hands i j]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hu).2
  by_cases a : Ψ (insert i u) = 0
  · rw [a, inner_zero_left]
  by_cases b : Ψ (insert j u) = 0
  · rw [b, inner_zero_right]
  have o := overlap (F := F) hh E Ψ (insert i u) (insert j u)
  rw [still] at o
  simp only [PiLp.zero_apply, inner_zero_left, inner_zero_right, sub_zero] at o
  refine (mul_eq_zero.mp o).resolve_left ?_
  exact_mod_cast sub_ne_zero.mpr (differ i j u hij hi hj a b)

/-- So the average agreement of all pairs is at most `1 / N`, and by `Accord.needed` nothing in the universe shows what the clocks show. -/
theorem none {F : Finset (Fin N) → ℝ} {h : W →ₗ[ℂ] W} (hh : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) {E : ℝ} {Ψ : World N W} (one : ‖Ψ‖ = 1) (still : rest F h E Ψ = 0)
    (differ : ∀ i j u, i ≠ j → i ∉ u → j ∉ u → Ψ (insert i u) ≠ 0 → Ψ (insert j u) ≠ 0 → F (insert i u) ≠ F (insert j u)) : accord (hand (N := N) (W := W)) Ψ ≤ 1 / N := by
  have z : ∀ i, ∑ j, (⟪hand i Ψ, hand j Ψ⟫_ℂ).re ≤ 1 := fun i => by
    rw [Finset.sum_eq_single i]
    · have l := (hand (W := W) i).le_of_opNorm_le (hand_small i) Ψ
      rw [one, mul_one] at l
      rw [show (⟪hand i Ψ, hand i Ψ⟫_ℂ).re = ‖hand i Ψ‖ ^ 2 from @inner_self_eq_norm_sq ℂ _ _ _ _ _]
      exact pow_le_one₀ (norm_nonneg _) l
    · intro j _ hj
      rw [nothing hh still differ hj.symm, Complex.zero_re]
    · exact fun k => absurd (Finset.mem_univ i) k
  rw [accord, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with n | n
  · subst n; simp
  have p : (0 : ℝ) < N := by exact_mod_cast n
  rw [div_le_div_iff₀ (by positivity) p]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => z i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  nlinarith

/-- The energy of clocks that attract each other: `ω` for each quantum, minus `g k l` for each pair of quanta at the clocks `k` and `l`. -/
noncomputable def attract (ω : ℝ) (g : Fin N → Fin N → ℝ) (s : Finset (Fin N)) : ℝ := ω * s.card - (∑ k ∈ s, ∑ l ∈ s.erase k, g k l) / 2

/-- **What gravity charges for a move.** If a quantum moves from clock `j` to clock `i`, the energy changes by the difference of the attraction of all other quanta at the two places. -/
theorem move (ω : ℝ) {g : Fin N → Fin N → ℝ} (sym : ∀ k l, g k l = g l k) {i j : Fin N} {u : Finset (Fin N)} (hi : i ∉ u) (hj : j ∉ u) :
    attract ω g (insert i u) - attract ω g (insert j u) = ∑ k ∈ u, g j k - ∑ k ∈ u, g i k := by
  have e : ∀ m, m ∉ u → ∑ k ∈ insert m u, ∑ l ∈ (insert m u).erase k, g k l = 2 * ∑ k ∈ u, g m k + ∑ k ∈ u, ∑ l ∈ u.erase k, g k l := fun m hm => by
    rw [Finset.sum_insert hm, Finset.erase_insert hm]
    have : ∀ k ∈ u, ∑ l ∈ (insert m u).erase k, g k l = g m k + ∑ l ∈ u.erase k, g k l := fun k hk => by
      have mk : m ≠ k := fun h => hm (h ▸ hk)
      rw [Finset.erase_insert_of_ne mk, Finset.sum_insert (fun h => hm (Finset.mem_of_mem_erase h)), sym]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    ring
  rw [attract, attract, e i hi, e j hj, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
  ring

#print axioms hand_apply
#print axioms hand_small
#print axioms rest_apply
#print axioms overlap
#print axioms hands
#print axioms part
#print axioms price
#print axioms nothing
#print axioms none
#print axioms move
end Drifts

#print axioms Drifts.hand_small
#print axioms Drifts.overlap
#print axioms Drifts.hands
#print axioms Drifts.price
#print axioms Drifts.nothing
#print axioms Drifts.none
#print axioms Drifts.move
