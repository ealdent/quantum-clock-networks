import Onestate

/- **An atom, a size, and the numbers.** This file prepares `Alltogether`. It contains an atom with two levels. Its dipole steps from the upper level to the lower one, and it takes up a quantum by the opposite step. The file shows that such an atom, together with the size of the universe, is a `Stage` in the sense of `Onestate`. It also contains the numbers for which all errors are small. -/
namespace Oneatom
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Atomlight Truecounts Strength Populated Onestate
open Truelight hiding level
open Friedmann (link step step_at)
open Lawstands (Two level level_inner level_one)

section atom

/-- The law of the atom alone. The lower level has the energy `e` and the upper one `e + ω`. -/
noncomputable def beats (e ω t : ℝ) : Two ≃ₗᵢ[ℂ] Two := swing (fun b => turn (-(e + if b then ω else 0) * t)) (fun _ => turn_norm _) (LinearIsometryEquiv.refl ℂ ℂ)

theorem beats_level (e ω t : ℝ) (b : Bool) : beats e ω t (level b) = turn (-(e + if b then ω else 0) * t) • level b := same fun c => by
  rw [beats, swing_at, at_smul, level, only_at]
  by_cases h : c = b
  · subst h; rfl
  · rw [if_neg h, map_zero, smul_zero, smul_zero]

theorem beats_cont (e ω : ℝ) (v : Two) : Continuous fun t => beats e ω t v :=
  Lawstands.swing_cont (X := Bool) (W := ℂ) (p := fun t b => turn (-(e + if b then ω else 0) * t)) (fun _ _ => turn_norm _) (fun _ => Lawstands.turn_cont _) (R := fun _ => LinearIsometryEquiv.refl ℂ ℂ) (fun _ => continuous_const) v

theorem beats_group (e ω s t : ℝ) (v : Two) : beats e ω (s + t) v = beats e ω s (beats e ω t v) := same fun b => by
  rw [beats, beats, beats, swing_at, swing_at, swing_at, mul_add, turn_add, mul_comm, mul_smul]
  rfl

/-- The dipole of the atom: the step from the upper level to the lower one. -/
noncomputable def dipole : Two →L[ℂ] Two := step (level true) (level false)

/-- What the atom does if it takes up a quantum: the step from the lower level to the upper one, with the strength `a`. -/
noncomputable def takes (a : ℝ) : Two →L[ℂ] Two := (a : ℂ) • step (level false) (level true)

theorem step_star (u u' : Two) : adjoint (step u u') = step u' u := ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, step_at, step_at, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem step_small (b c : Bool) : ‖step (level b) (level c)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
  rw [step_at, norm_smul, level_one, mul_one, one_mul]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [level_one, one_mul])

/-- The dipole is never larger than one half. -/
theorem dipole_le (x : Two) : 2 * ‖⟪x, dipole x⟫_ℂ‖ ≤ (⟪x, (1 : Two →L[ℂ] Two) x⟫_ℂ).re := by
  have o : Orthonormal ℂ level := orthonormal_iff_ite.mpr level_inner
  have b := o.sum_inner_products_le x (s := Finset.univ)
  rw [Fintype.sum_bool] at b
  have e : ⟪x, dipole x⟫_ℂ = ⟪level true, x⟫_ℂ * ⟪x, level false⟫_ℂ := by rw [dipole, step_at, inner_smul_right]
  have r : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [ContinuousLinearMap.one_apply, r, e, norm_mul, norm_inner_symm x]
  nlinarith [sq_nonneg (‖⟪level true, x⟫_ℂ‖ - ‖⟪level false, x⟫_ℂ‖)]

end atom

section any
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

theorem grow_norm (C : ℕ) : ‖grow (Q := Q) C‖ ≤ C + 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
  have s : ‖adjoint (hand (W := Q) ()) (shade (rise C) (rise_le C) x)‖ ≤ ‖x‖ := by
    rw [Travels.hand_take, Anyroom.put_norm]
    exact weigh_small x
  rw [grow, ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ContinuousLinearMap.mul_apply]
  exact mul_le_mul_of_nonneg_left s (by positivity)

omit [CompleteSpace Q] in
theorem stay_norm (C : ℕ) : ‖stay (Q := Q) C‖ ≤ 2 * C + 3 / 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
  have s : ‖shade (hold C) (hold_le C) x‖ ≤ ‖x‖ := weigh_small x
  rw [stay, ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left s (by positivity)

end any

section stage

/-- The size is in the level `m`, and the atom is up or low. -/
noncomputable def place (b : Bool) (m : ℕ) : Field Unit Two := only (Finsupp.single () m) (level b)

theorem places (b : Bool) : Orthonormal ℂ (place b) := by
  classical
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [place, place, only_inner, only_at]
  by_cases ij : i = j
  · subst ij; rw [if_pos rfl, if_pos rfl, inner_self_eq_norm_sq_to_K, level_one]; simp
  · rw [if_neg ij, if_neg fun e => ij (Finsupp.single_injective () e), inner_zero_right]

theorem nothing (m : ℕ) : (only (Finsupp.single () m) (0 : Two) : Field Unit Two) = 0 := by
  have := Friedmann.only_smul (Finsupp.single () m) (0 : ℂ) (0 : Two)
  rwa [zero_smul, zero_smul] at this

theorem step_place (b c d : Bool) (m : ℕ) : beside (κ := Unit) (step (level b) (level c)) (place d m) = if b = d then place c m else 0 := by
  rw [place, beside_only, step_at, level_inner]
  split_ifs
  · rw [one_smul, place]
  · rw [zero_smul, nothing]

theorem takes_place (a : ℝ) (d : Bool) (m : ℕ) : beside (κ := Unit) (takes a) (place d m) = if d then 0 else (a : ℂ) • place true m := by
  rw [place, beside_only, takes, ContinuousLinearMap.smul_apply, step_at, level_inner]
  cases d
  · rw [if_pos rfl, one_smul, Friedmann.only_smul, if_neg (by decide), place]
  · rw [if_neg (by decide), zero_smul, smul_zero, nothing, if_pos rfl]

/-- What the atom does if it gives a quantum: it goes to the lower level. -/
noncomputable def gives (a : ℝ) : Two →L[ℂ] Two := (a : ℂ) • step (level true) (level false)

theorem gives_place (a : ℝ) (d : Bool) (m : ℕ) : beside (κ := Unit) (gives a) (place d m) = if d then (a : ℂ) • place false m else 0 := by
  rw [place, beside_only, gives, ContinuousLinearMap.smul_apply, step_at, level_inner]
  cases d
  · rw [if_neg (by decide), zero_smul, smul_zero, nothing, if_neg (by decide)]
  · rw [if_pos rfl, one_smul, Friedmann.only_smul, if_pos rfl, place]

theorem takes_star (a : ℝ) : adjoint (takes a) = gives a := ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, takes, gives, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, step_at, step_at, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm, Complex.conj_ofReal]
  ring

theorem beside_gives (a : ℝ) : adjoint (beside (κ := Unit) (takes a)) = beside (gives a) := (beside_star _).trans (congrArg _ (takes_star a))

theorem asks_star : adjoint (beside (κ := Unit) (step (level true) (level true))) = beside (step (level true) (level true)) := (beside_star _).trans (congrArg _ (step_star _ _))

theorem on_place (m : ℕ) : beside (κ := Unit) (step (level true) (level true)) (place true m) = place true m := by rw [step_place, if_pos rfl]

theorem off_place (m : ℕ) : beside (κ := Unit) (step (level true) (level true)) (place false m) = 0 := by rw [step_place, if_neg (by decide)]

theorem dips_place (m : ℕ) : beside (κ := Unit) dipole (place true m) = place false m := (step_place true false true m).trans (if_pos rfl)

theorem rests_place (m : ℕ) : beside (κ := Unit) dipole (place false m) = 0 := (step_place true false false m).trans (if_neg (by decide))

theorem grow_place {C m : ℕ} (hm : m < C) (b : Bool) : grow C (place b m) = (link m : ℂ) • place b (m + 1) := (grow_only hm (level b)).trans (Friedmann.only_smul _ _ _)

theorem stay_place {C m : ℕ} (hm : m ≤ C) (b : Bool) : stay C (place b m) = ((2 * m + 3 / 2 : ℝ) : ℂ) • place b m := (stay_only hm (level b)).trans (Friedmann.only_smul _ _ _)

theorem turns (e ω : ℝ) (b : Bool) (m : ℕ) (t : ℝ) : sizes (beats e ω) t (place b m) = turn (-(e - 2 * m + if b then ω else 0) * t) • place b m := by
  rw [place, law_only, beats_level, Friedmann.only_smul, smul_smul, ← turn_add, energy_one]
  congr 2
  ring

theorem dipole_small (x : Field Unit Two) : 2 * ‖⟪x, beside (κ := Unit) dipole x⟫_ℂ‖ ≤ (⟪x, (1 : Field Unit Two →L[ℂ] Field Unit Two) x⟫_ℂ).re := by
  have := lift (κ := Unit) dipole_le x
  rwa [show beside (κ := Unit) (1 : Two →L[ℂ] Two) = 1 from Uneventful.beside_one] at this

/-- **Size and atom are such a stage.** -/
theorem stage (C : ℕ) (a e ω : ℝ) : Stage (sizes (beats e ω)) (place true) (place false) (beside (step (level true) (level true))) (grow C) (stay C) (beside dipole) (beside (takes a)) C a e ω where
  hu := places true
  hl := places false
  sym := asks_star
  on := on_place
  off := off_place
  pA := grow_free C _
  pD := stay_free C _
  growsu _ hm := grow_place hm true
  growsl _ hm := grow_place hm false
  staysu _ hm := stay_place hm true
  staysl _ hm := stay_place hm false
  dips := dips_place
  rests := rests_place
  lifts m := takes_place a false m
  top m := takes_place a true m
  drops m := (congrArg (fun X : Field Unit Two →L[ℂ] Field Unit Two => X (place true m)) (beside_gives a)).trans (gives_place a true m)
  bottom m := (congrArg (fun X : Field Unit Two →L[ℂ] Field Unit Two => X (place false m)) (beside_gives a)).trans (gives_place a false m)
  turnsu m t := turns e ω true m t
  turnsl m t := (turns e ω false m t).trans (by rw [if_neg (by decide), add_zero])
  leA := size_le C
  leB := dipole_small
  normA := grow_norm C
  normD := stay_norm C
  normB := (beside_norm _).trans (step_small _ _)

end stage

section numbers

/-- There are numbers `K`, `L` and `N₀` for which all errors are small. -/
theorem numbers {T G ε : ℝ} (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ (c : ℝ) (K L N₀ : ℕ), 0 < c ∧ 3 * c ≤ 1 ∧ 68 * c ≤ ε ^ 2 ∧ 1088 * c ≤ ε ^ 4 ∧ 3 * c ≤ ε ∧ 10 * G * c ≤ ε ∧ K ≠ 0 ∧ L ≠ 0 ∧ N₀ ≠ 0 ∧ 1 / (K : ℝ) ≤ c ∧ 2 / √(L : ℝ) ≤ c ∧ 2 * (T * (G * (2 * (L * √(1 / N₀))))) ≤ c ∧ √(K : ℝ) * √(1 / N₀) ≤ c ∧ L * √(1 / N₀) ≤ c := by
  obtain ⟨c, c0, h1, h2, h5, h3, h4⟩ : ∃ c : ℝ, 0 < c ∧ 3 * c ≤ 1 ∧ 68 * c ≤ ε ^ 2 ∧ 1088 * c ≤ ε ^ 4 ∧ 3 * c ≤ ε ∧ 10 * G * c ≤ ε := by
    have small : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), a * c ≤ b := fun {a b} _ b0 => by
      have t : Filter.Tendsto (fun c : ℝ => a * c) (nhds 0) (nhds (a * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at t
      exact (t.eventually (gt_mem_nhds b0)).filter_mono nhdsWithin_le_nhds |>.mono fun _ => le_of_lt
    obtain ⟨c, c0, x⟩ := (eventually_mem_nhdsWithin.and ((small zero_le_three one_pos).and ((small (a := 68) (by norm_num) (pow_pos e0 2)).and ((small (a := 1088) (by norm_num) (pow_pos e0 4)).and ((small zero_le_three e0).and (small (a := 10 * G) (by positivity) e0)))))).exists
    exact ⟨c, c0, x⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 / c) ^ 2)
  have K0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
  have c1 : Continuous fun η : ℝ => 2 * (T * (G * (2 * (L * η)))) := by fun_prop
  have c2 : Continuous fun η : ℝ => √(K : ℝ) * η := by fun_prop
  have c3 : Continuous fun η : ℝ => L * η := by fun_prop
  have n1 := c1.continuousAt.eventually_lt (x₀ := (0 : ℝ)) (continuousAt_const (y := c)) (by simpa using c0)
  have n2 := c2.continuousAt.eventually_lt (x₀ := (0 : ℝ)) (continuousAt_const (y := c)) (by simpa using c0)
  have n3 := c3.continuousAt.eventually_lt (x₀ := (0 : ℝ)) (continuousAt_const (y := c)) (by simpa using c0)
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.mp (n1.and (n2.and n3))
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / d) ^ 2)
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
  have small : √(1 / (N : ℝ)) < d := by
    rw [Real.sqrt_lt' d0, div_lt_iff₀ N0, ← div_lt_iff₀' (by positivity)]
    simpa [div_pow] using hN
  obtain ⟨a1, a2, a3⟩ := hd (y := √(1 / (N : ℝ))) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]; exact small)
  refine ⟨c, K, L, N, c0, h1, h2, h5, h3, h4, by exact_mod_cast K0.ne', by exact_mod_cast L0.ne', by exact_mod_cast N0.ne', ?_, ?_, a1.le, a2.le, a3.le⟩
  · rw [div_le_iff₀ K0, ← div_le_iff₀' c0]; exact hK.le
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr L0), ← div_le_iff₀' c0]; exact Real.le_sqrt_of_sq_le hL.le

/-- If each history nearly has its largest reach `r j`, then what is missing from Friedmann's equation is small. -/
theorem misses {J : Type*} [Fintype J] {E r d : J → ℝ} {F δ ε : ℝ} (r0 : ∀ j, 0 ≤ r j) (le : ∀ j, r j ≤ E j) (near : ∀ j, E j - r j ≤ d j) (F0 : 0 ≤ F) (e0 : 0 ≤ ε) (sum : ∑ j, E j ≤ 2 * F) (small : ∑ j, d j ≤ δ * F) (hδ : 4 * δ ≤ ε ^ 2) : ∑ j, √(E j ^ 2 - r j ^ 2) ≤ ε * F := by
  have d0 : ∀ j, 0 ≤ d j := fun j => (sub_nonneg.mpr (le j)).trans (near j)
  have E0 : ∀ j, 0 ≤ E j := fun j => (r0 j).trans (le j)
  have each : ∀ j, √(E j ^ 2 - r j ^ 2) ≤ √(2 * E j) * √(d j) := fun j => by
    rw [← Real.sqrt_mul (by linarith [E0 j])]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [mul_le_mul_of_nonneg_left (near j) (add_nonneg (E0 j) (r0 j)), mul_nonneg (d0 j) (sub_nonneg.mpr (le j))]
  refine (Finset.sum_le_sum fun j _ => each j).trans ((Real.sum_sqrt_mul_sqrt_le _ (fun j => by linarith [E0 j]) d0).trans ?_)
  rw [← Finset.mul_sum, ← Real.sqrt_mul (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => E0 j])]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have s0 : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => d0 j
  refine (mul_le_mul (mul_le_mul_of_nonneg_left sum zero_le_two) small s0 (by linarith)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hδ (mul_nonneg F0 F0)]

end numbers

#print axioms beats_level
#print axioms beats_cont
#print axioms beats_group
#print axioms step_star
#print axioms step_small
#print axioms dipole_le
#print axioms grow_norm
#print axioms stay_norm
#print axioms places
#print axioms nothing
#print axioms step_place
#print axioms takes_place
#print axioms gives_place
#print axioms takes_star
#print axioms beside_gives
#print axioms asks_star
#print axioms on_place
#print axioms off_place
#print axioms dips_place
#print axioms rests_place
#print axioms grow_place
#print axioms stay_place
#print axioms turns
#print axioms dipole_small
#print axioms stage
#print axioms numbers
#print axioms misses
end Oneatom
