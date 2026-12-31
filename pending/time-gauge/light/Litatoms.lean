import Everylight
import Sharedtime

/- **The bound of `Manywaves` is not empty.** It says that a body in light changes at least by a fixed number times the strength of the light on it. This would say nothing if the light never had any strength in an unchanging state. Here the bodies act on one wave, each by one quantity `d b` with the square one, for example atoms with two levels. In *every* unchanging state the strength of the light on such a body is then at least twice the square of its coupling times the square of the mean strength of the wave, up to a small error (`strength_low`). The reason is that the light in the histories acts on the body at each time as strongly as in the state, and that a wave that is weak at one time is strong a quarter of a round later (`quarter`). And there are closed universes in one state that never changes, with any finite number of such bodies, in which this strength is at least a fixed number, whatever the number of quanta is (`lit_universes`). `lit_atoms` puts in two atoms.

These universes have one wave that acts on the bodies. For light with many waves the bound of `Manywaves` holds, but it is not shown here that there are unchanging states with much light in all of the waves. -/
namespace Litatoms
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Populated (sizes does)
open Tieduniverse (Strong)
open Bodybound (forced)
open Sharedtime (placed sized does_small side_by_side)
open Standstill Restless Onlyeven Bodylaw Eachbody Askeach Commontime Strongstate Stirring Manywaves Everylight
open Twobodies (law_there Pair place inside_place place_apart gap turnover gap_sym turnover_sym)

section wave
variable {κ : Type*} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {d : Q →L[ℂ] Q} {f : κ → ℝ} {l : κ} {J : Type} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A quantity with the square one does not change the length of a state. -/
theorem same_length (sym : adjoint d = d) (sq : d * d = 1) (q : Q) : ‖d q‖ = ‖q‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  have k : ⟪d q, d q⟫_ℂ = ⟪q, q⟫_ℂ := by
    rw [← adjoint_inner_right, sym, ← ContinuousLinearMap.mul_apply, sq, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
  exact_mod_cast k

/-- The force of one classical wave on a body in a state of length one. It goes up and down with the wave. -/
theorem one_force (sym : adjoint d = d) (sq : d * d = 1) (r : ℝ) (z : J → κ → ℂ) (t : ℝ) (j : J) {q : Q} (one : ‖q‖ = 1) : ‖forced (fun _ : κ => (r : ℂ) • d) f {l} z t j q‖ ^ 2 = 4 * r ^ 2 * (z j l * turn (-f l * t)).re ^ 2 := by
  have e : forced (fun _ : κ => (r : ℂ) • d) f {l} z t j = ((2 * r * (z j l * turn (-f l * t)).re : ℝ) : ℂ) • d := by
    rw [forced, drive, Finset.sum_singleton, smul_smul, map_smulₛₗ, sym, ← add_smul, Complex.add_conj]
    congr 2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [e, ContinuousLinearMap.smul_apply, norm_smul, same_length sym sq, one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **A quarter of a round later.** The squares of the two positions of the hand add up to the square of its length. -/
theorem quarter (z : ℂ) {v : ℝ} (v0 : v ≠ 0) : (z * turn (-v * 0)).re ^ 2 + (z * turn (-v * (Real.pi / (2 * v)))).re ^ 2 = ‖z‖ ^ 2 := by
  have a : turn (-v * 0) = 1 := by simp [turn]
  have b : turn (-v * (Real.pi / (2 * v))) = -Complex.I := by
    rw [show -v * (Real.pi / (2 * v)) = -(Real.pi / 2) by field_simp, turn, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [a, b, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

omit [InnerProductSpace ℂ W] in
/-- The strength of the light in the histories, at the start and a quarter of a round later. -/
theorem lit_pair [Fintype J] (sym : adjoint d = d) (sq : d * d = 1) (r : ℝ) (f0 : f l ≠ 0) {χ : J → Field κ W} {w : J → κ → ℂ} (w1 : ∀ j, ‖w j l‖ = 1) (ρ : J → κ → ℝ) (m : J → ℝ → Q ≃ₗᵢ[ℂ] Q) {q : J → Q} (one : ∀ j, ‖q j‖ = 1) :
    lit (fun _ => (r : ℂ) • d) f {l} χ w ρ m q Finset.univ 0 + lit (fun _ => (r : ℂ) • d) f {l} χ w ρ m q Finset.univ (Real.pi / (2 * f l)) = 4 * r ^ 2 * ∑ j, ‖χ j‖ ^ 2 * ρ j l ^ 2 := by
  rw [lit, lit, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_force sym sq r _ _ _ (by rw [LinearIsometryEquiv.norm_map, one]), one_force sym sq r _ _ _ (by rw [LinearIsometryEquiv.norm_map, one])]
  have k := quarter ((ρ j l : ℂ) * w j l) f0
  have n : ‖(ρ j l : ℂ) * w j l‖ ^ 2 = ρ j l ^ 2 := by rw [norm_mul, w1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [n] at k
  rw [← k]
  ring

/-- Numbers: a mean of squares is at least the square of the mean. -/
theorem mean_square [Fintype J] {p x : J → ℝ} (p0 : ∀ j, 0 ≤ p j) (one : ∑ j, p j = 1) : (∑ j, x j * p j) ^ 2 ≤ ∑ j, p j * x j ^ 2 := by
  have k := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => √(p j)) fun j => √(p j) * x j
  have e1 : ∀ j, √(p j) * (√(p j) * x j) = x j * p j := fun j => by rw [← mul_assoc, Real.mul_self_sqrt (p0 j), mul_comm]
  have e2 : ∀ j, (√(p j) * x j) ^ 2 = p j * x j ^ 2 := fun j => by rw [mul_pow, Real.sq_sqrt (p0 j)]
  simp only [e1, e2, Real.sq_sqrt (p0 _), one, one_mul] at k
  exact k

end wave

section bodies
variable {κ : Type*} [Countable κ] {β : Type} [Fintype β] {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {f : κ → ℝ} {l : κ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {N : κ → ℕ} {Φ : Field κ W} {T δ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → ∀ b, Q b} {c e : β → ℝ} {d : ∀ b, Q b →L[ℂ] Q b} {r : β → ℝ}

omit [Fintype β] in
/-- **The strength of the light on a body is at least the strength of the wave.** `Φ` is a state with histories as in `Manywaves.Moved` for a time of at least a quarter of a round. The body `b` acts on one wave `l` by `r b` times a quantity with the square one. Then the strength of the light on the body is at least twice the square of `r b` times the square of the mean strength of the wave in `Φ`, up to a multiple of the error `δ`. -/
theorem strength_low (fl : 0 < f l) (one : ‖Φ‖ = 1) (b : β) (sym : adjoint (d b) = d b) (sq : d b * d b = 1) (long : Real.pi / (2 * f l) ≤ T) (contP : ∀ v, Continuous fun t => P b t v) (M : Moved c e f R U g E P (fun b _ => (r b : ℂ) • d b) N {l} Φ T δ χ w ρ q) : 2 * r b ^ 2 * (⟪Φ, dim l (N l) Φ⟫_ℂ).re ^ 2 - (4 * r b ^ 2 + 1) * δ ≤ strength (E b) (fun _ : κ => (r b : ℂ) • d b) N {l} Φ := by
  choose m hm using fun j : J => Lawstands.wave_law (f := f) contP (fun _ : κ => (r b : ℂ) • d b) {l} fun k => (ρ j k : ℂ) * w j k
  have t0 : 0 ≤ Real.pi / (2 * f l) := by positivity
  have h1 := (abs_le.mp (M.light b m hm 0 le_rfl (t0.trans long))).2
  have h2 := (abs_le.mp (M.light b m hm _ t0 long)).2
  have pair := lit_pair (χ := χ) sym sq (r b) fl.ne' (fun j => M.common.waves.phases j l) ρ m fun j => (M.common.has b).unit j
  have ms := mean_square (x := fun j => ρ j l) (fun j => sq_nonneg ‖χ j‖) M.common.waves.chances
  have near := abs_le.mp (M.common.strong l (Finset.mem_singleton_self l))
  set S := (⟪Φ, dim l (N l) Φ⟫_ℂ).re with hS
  set x := ∑ j, ρ j l * ‖χ j‖ ^ 2 with hx
  have x1 : x ≤ 1 := by
    rw [← M.common.waves.chances]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (M.common.waves.strengths j l).2
  have x0 : 0 ≤ x := Finset.sum_nonneg fun j _ => mul_nonneg (M.common.waves.strengths j l).1 (sq_nonneg _)
  have S1 : |S| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [one, one_mul, ← one]
    exact Truecounts.dim_small l (N l) Φ
  have S2 := abs_le.mp S1
  have δ0 : 0 ≤ δ := by linarith [near.1, near.2]
  have k : S ^ 2 - 2 * δ ≤ x ^ 2 := by
    have n1 : S - x ≤ δ := by linarith [near.1]
    have n2 : -δ ≤ S - x := by linarith [near.2]
    by_cases p : 0 ≤ S + x
    · nlinarith [mul_le_mul_of_nonneg_right n1 p]
    · nlinarith [mul_le_mul_of_nonneg_right n2 (by linarith : 0 ≤ -(S + x))]
  have r0 := sq_nonneg (r b)
  have k1 := mul_le_mul_of_nonneg_left (k.trans ms) r0
  linarith

variable [DecidableEq β] [∀ b, FiniteDimensional ℂ (Q b)] [DecidableEq κ] {k : κ} {h : ∀ b, Q b →L[ℂ] Q b}

/-- **There are universes with strong light in this sense, for any finite number of bodies.** The body `b` has finitely many levels, the energy `h b`, and acts on the wave `l` by `r b` times a quantity `d b` with the square one. The energy and `d b` have no common state that they only multiply by a number. Then there are numbers `c b > 0` with this property. For all large numbers of quanta there is a closed universe in one state that never changes, whose histories are as in `Manywaves.Moved`, and in which the light acts on the body `b` with a strength of at least a quarter of the square of `r b`. So the change is at least a fixed number. -/
theorem lit_universes [FiniteDimensional ℂ W] [Nontrivial W] (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) (sym : ∀ b, adjoint (h b) = h b) (dsym : ∀ b, adjoint (d b) = d b) (sq : ∀ b, d b * d b = 1) (none : ∀ b, ∀ q : Q b, ‖q‖ = 1 → (∃ c : ℂ, h b q = c • q) → (∃ c : ℂ, d b q = c • q) → False) (r0 : ∀ b, r b ≠ 0) :
    ∃ (R : ℝ → W ≃ₗᵢ[ℂ] W) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (c : β → ℝ), Lone (∑ b, E b (h b)) R ∧ (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ N : κ → ℕ, N₀ ≤ N l →
      ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (Φ : Field κ (Field Unit W)), |e| ≤ 1 ∧ Strong f k l (later e R) (∑ b, E b ((r b : ℂ) • d b)) N U Φ ∧
        (∀ b, r b ^ 2 / 4 ≤ strength (placed E b) (fun _ : κ => (r b : ℂ) • d b) N {l} Φ) ∧
        ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit W)) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b), Moved c (fun _ => 0) f (sizes (later e R)) U (does fun _ => ∑ b, E b ((r b : ℂ) • d b)) (placed E) P (fun b _ => (r b : ℂ) • d b) N {l} Φ T δ χ w ρ q := by
  choose P hP contP using fun b => law_there (sym b)
  have symH : adjoint (∑ b, E b (h b)) = ∑ b, E b (h b) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← (hE b).star, sym]
  obtain ⟨R, hR, _⟩ := law_there symH
  obtain ⟨c, c0, all⟩ := every_force (h := h) (D := fun b => Submodule.span ℝ {d b}) (A := fun b => ‖(r b : ℂ) • d b‖) (fun b => norm_nonneg _) fl fun b => dipole_stirs (none b)
  obtain ⟨N₁, there⟩ := strong_there hR (∑ b, E b ((r b : ℂ) • d b)) kl two fl (K := 1) one_ne_zero
  refine ⟨R, P, c, hR, c0, fun δ δ0 T₀ => ?_⟩
  -- the error is small beside the strength
  obtain ⟨x, x0, xδ, xb⟩ := low (e := fun b => r b ^ 2 / 4 / (4 * r b ^ 2 + 1)) (fun b => by have := r0 b; positivity) δ0
  obtain ⟨T, T1, T0, all⟩ := all (f l) x (max T₀ (Real.pi / (2 * f l))) fl x0
  obtain ⟨r₁, N₀, r1, all⟩ := all (∑ b, ‖(r b : ℂ) • d b‖) (Finset.sum_nonneg fun b _ => norm_nonneg _)
  refine ⟨T, (le_max_left _ _).trans T1, T0, max N₀ N₁, fun N big => ?_⟩
  obtain ⟨e, U, M, Ψ, small, strong⟩ := there N ((le_max_right _ _).trans big)
  refine ⟨e, U, _, small, strong, ?_⟩
  obtain ⟨hU, one, still, much⟩ := strong
  have B := sized (side_by_side hE apart hP hR (fun b (_ : κ) => (r b : ℂ) • d b) {l} e)
  have at_l : ∀ j ∈ ({l} : Finset κ), j = l := fun j hj => Finset.mem_singleton.mp hj
  obtain ⟨J, y, χ, w, ρ, q, M⟩ := all (fun b => b) f {l} (fun b _ => (r b : ℂ) • d b) (placed E) P (sizes (later e R)) (does fun _ => ∑ b, E b ((r b : ℂ) • d b)) U N _
    ⟨fun j hj => by rw [at_l j hj], fun j hj => by rw [at_l j hj], fun b => by rw [Finset.sum_singleton], does_small (Sharedtime.force hE (fun b => (r b : ℂ) • d b) l), fun b _ _ z => dipole_real (dsym b) (r b) z⟩
    B (Tieduniverse.one_wave kl hU) one (Anystate.never_hardly one (fun t => ⟨1, by rw [still t, one_smul]⟩) T r1.le) fun j hj => by rw [at_l j hj]; exact (le_max_left _ _).trans big
  refine ⟨fun b => ?_, J, y, χ, w, ρ, q, ⟨M.common.weaker x0.le xδ, fun b m hm t t0 tT => (M.light b m hm t t0 tT).trans xδ, fun b m hm S => ?_, fun b => ?_⟩⟩
  · refine le_trans ?_ (strength_low fl one b (dsym b) (sq b) ((le_max_right _ _).trans T1) (contP b) M)
    have k := (le_div_iff₀ (by positivity)).mp (xb b)
    have r1 := sq_nonneg (r b)
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) much 2) r1
    linarith
  · obtain ⟨X, X1, t, t0, tT, more⟩ := M.moves b m hm S
    exact ⟨X, X1, t, t0, tT, by linarith⟩
  · obtain ⟨X, X1, t, t0, tT, more⟩ := M.changes b
    exact ⟨X, X1, t, t0, tT, by linarith⟩

end bodies

section atoms

/-- The change of the level, done twice, is nothing. -/
theorem turn_twice : turnover 1 * turnover 1 = 1 := ContinuousLinearMap.ext fun v => by
  ext j
  rw [ContinuousLinearMap.mul_apply, Twobodies.entries, Fintype.sum_bool, Twobodies.turnover_at, Twobodies.turnover_at, Twobodies.entries (turnover 1) v true, Twobodies.entries (turnover 1) v false]
  simp only [Fintype.sum_bool, Twobodies.turnover_at]
  cases j <;> simp

/-- The energy of an atom with two different levels and the change of the level have no common state that they only multiply by a number. -/
theorem no_common {ω : ℝ} (w0 : ω ≠ 0) (q : Twobodies.One Bool) (one : ‖q‖ = 1) (e1 : ∃ c : ℂ, gap ω q = c • q) (e2 : ∃ c : ℂ, turnover 1 q = c • q) : False := by
  have F : Samepitch.force (fun _ : Unit => turnover 1) {()} (fun _ => (1 : ℝ)) 1 (fun _ => 1) = turnover 1 := by
    rw [Samepitch.force, Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_singleton, one_smul]
  have z := Twobodies.atom_wakes (f := fun _ : Unit => (1 : ℝ)) (s := {()}) (a := fun _ => turnover 1) w0 (fun _ _ => Twobodies.turnover_cross 1) 1 q one (fun _ => 1) e1 (by rw [F]; exact e2) (by rw [F, turnover_sym]; exact e2)
  rw [F] at z
  exact one_ne_zero (Twobodies.turnover_zero z)

/-- **Two atoms, equal or different.** The levels of the atom `b` have the distance `ω b`, and it acts on the wave `l` with the strength `r b`. There are universes as in `lit_universes`. -/
theorem lit_atoms {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k l : κ} (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {ω r : Bool → ℝ} (w0 : ∀ b, ω b ≠ 0) (r0 : ∀ b, r b ≠ 0) :
    ∃ (R : ℝ → Pair Bool ≃ₗᵢ[ℂ] Pair Bool) (P : ∀ _ : Bool, ℝ → Twobodies.One Bool ≃ₗᵢ[ℂ] Twobodies.One Bool) (c : Bool → ℝ), Lone (∑ b, place b (gap (ω b))) R ∧ (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ N : κ → ℕ, N₀ ≤ N l →
      ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit (Pair Bool)) ≃ₗᵢ[ℂ] Field κ (Field Unit (Pair Bool))) (Φ : Field κ (Field Unit (Pair Bool))), |e| ≤ 1 ∧ Strong f k l (later e R) (∑ b, place b ((r b : ℂ) • turnover 1)) N U Φ ∧
        (∀ b, r b ^ 2 / 4 ≤ strength (placed (place (n := Bool)) b) (fun _ : κ => (r b : ℂ) • turnover 1) N {l} Φ) ∧
        ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit (Pair Bool))) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Bool → Twobodies.One Bool), Moved c (fun _ => 0) f (sizes (later e R)) U (does fun _ => ∑ b, place b ((r b : ℂ) • turnover 1)) (placed (place (n := Bool))) P (fun b _ => (r b : ℂ) • turnover 1) N {l} Φ T δ χ w ρ q :=
  lit_universes (Q := fun _ : Bool => Twobodies.One Bool) (d := fun _ => turnover 1) inside_place place_apart kl two fl (fun b => gap_sym (ω b)) (fun _ => turnover_sym 1) (fun _ => turn_twice) (fun b => no_common (w0 b)) r0

end atoms

#print axioms same_length
#print axioms one_force
#print axioms quarter
#print axioms lit_pair
#print axioms mean_square
#print axioms strength_low
#print axioms lit_universes
#print axioms turn_twice
#print axioms no_common
#print axioms lit_atoms
end Litatoms
