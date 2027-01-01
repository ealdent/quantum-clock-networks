import Lawmoves
import Weakuniverse

/- **Time out of one unchanging state: Schrödinger's equation and a change that is there.** The two halves are joined. Matter with finitely many levels couples by one quantity `d` to finitely many waves of light with different frequencies, with the true strength of light and no largest number of quanta. The only condition on the matter is that no state is left alone both by its energy `h` and by `d`. Then there are states of matter and light that solve the equation without time, and in each of them the light shows a time for the matter (`time_from_light`): the matter that is found along the course of the light follows Schrödinger's equation, with an error that goes to zero with the strength of single quanta, and in a fixed time this equation changes the state of the matter by a fixed amount. The same holds in a closed universe with a size whose whole energy is zero (`time_in_universe`). No state is put in: that such solutions exist is a part of the theorems, and every solution whose field has this size does the same (`every_shown`). The size of the universe has one sharp level and acts on nothing. Its constant energy `e` is chosen for each solution so that the whole energy is zero. So `time_in_universe` is `time_from_light` with the energy counted from another zero. -/
namespace Timeandchange
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
open OneTime (turn)
open Waveclocks (Field energy beside)
open Portrait (area)
open Asklight (push seen rest acts)
open Lightclock (Timeless turned)
open Inlight (Evolves)
open Populated (sizes)
open Anymatter (floor)
open Strongstate (later later_cont)
open Pairsums Lightforce Wavesum Reallight Onedipole Lawmoves Weaklight Weakuniverse Zeroenergy
open Courses Meanbound Bodycourse Drifting Litbody

universe u

variable {κ : Type u} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **What it means here that the light shows a time.** `Φ` has the length one and solves the equation "energy times state = `E` times state" (`timeless`). For each light `z` that can be found there is the law `M z` of the matter in the classical light that begins at `z`: this is Schrödinger's equation with the field of this light. The states of the matter that are found along the course of the light follow these laws, up to the turning of a phase, and the mean square of the error after the time `t` is at most `(g t) ^ 2`. At some time up to `T` the laws have changed the states of the matter by more than `y` on the average. -/
structure Shown (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (d : W →L[ℂ] W) (r : κ → ℝ) (E : ℝ) (Φ : (κ →₀ ℕ) → W) (g T y : ℝ) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  timeless : Timeless f R (fun k => (r k : ℂ) • d) E Φ
  time : ∃ M : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W, (∀ z, Evolves R (M z) fun t => field r (turned f t z) • d) ∧
    (∀ t, 0 ≤ t → ∃ b : (κ → ℂ) → ℝ, Integrable b (area κ) ∧ (∀ᵐ z ∂(area κ), ‖turn (-E * t) • seen Φ (turned f t z) - M z t (seen Φ z)‖ ^ 2 ≤ b z) ∧ ∫ z, b z ∂(area κ) ≤ (g * t) ^ 2) ∧
    ∃ u, 0 ≤ u ∧ u ≤ T ∧ Changed (area κ) (fun z => M z u (seen Φ z)) (seen Φ) y

/-- **The two halves joined**, for one state. -/
theorem shown (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) {d : W →L[ℂ] W} (sym : adjoint d = d) {r : κ → ℝ} {E g T y : ℝ} {Φ : (κ →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (h : Timeless f R (fun k => (r k : ℂ) • d) E Φ) (g0 : 0 ≤ g) (hg : ∑ k, ‖(r k : ℂ) • d‖ ^ 2 ≤ g ^ 2) (y0 : 0 < y) (moves : ¬ Hardly (area κ) (turned f) (seen Φ) T y) (small : 4 * (g * T) ≤ y) : Shown f R d r E Φ g T (y / 2) := by
  obtain ⟨M, hM, near⟩ := Lighttime.light_time cont start one h hg
  refine ⟨one, h, M, fun z => ?_, near, law_changes (Lightclock.turned_keeps f) (seen_meas one.summable) ((Asklight.seen_norm one.summable).2.trans one.tsum_eq) g0 y0 near moves small⟩
  have := hM z
  simp only [push_field sym] at this
  exact this

/-- The number that bounds the strength of the waves in all states of `Weaklight.weak_states`. -/
noncomputable def most (γ N : ℝ) (ρ : κ → ℝ) (d : W →L[ℂ] W) : ℝ := (∑ k, ρ k ^ 2) * N + 2 / γ * (∑ k, ρ k ^ 2 * ‖d‖) * ∑ k, |ρ k| * √N

omit [DecidableEq κ] [CompleteSpace W] in
theorem strength_le {γ N l : ℝ} (γ0 : 0 < γ) (l0 : 0 < l) (l1 : l ≤ 1) (ρ : κ → ℝ) (d : W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (few : ∀ k, l ^ 2 * (quanta Φ k + 1) ≤ N) : strength γ (fun k => l * ρ k) (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ ≤ most γ N ρ d := by
  have l2 : l ^ 2 ≤ 1 := pow_le_one₀ l0.le l1
  refine add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)) (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (few k) (sq_nonneg (ρ k))
    linarith
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, abs_mul_abs_self]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := mul_le_mul_of_nonneg_right l2 (sq_nonneg (ρ k))
    linarith
  · rw [abs_mul, abs_of_pos l0, mul_comm l, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (quanta_nonneg _ _)]
    have := few k
    nlinarith [sq_nonneg l]

omit [DecidableEq κ] [CompleteSpace W] in
/-- The strength of single quanta. -/
theorem single_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (l : ℝ) (ρ : κ → ℝ) {d : W →L[ℂ] W} {d' : V →L[ℂ] V} (le : ‖d'‖ ≤ ‖d‖) : ∑ k, ‖((l * ρ k : ℝ) : ℂ) • d'‖ ^ 2 ≤ (l * √(∑ k, (ρ k * ‖d‖) ^ 2)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le 2) (sq_nonneg _)) (sq_nonneg _)

/-- **In the solutions with weak quanta and a field of a fixed size, the matter changes by a fixed amount in a fixed time.** -/
theorem all_change [FiniteDimensional ℂ W] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) {N m M : ℝ} (N0 : 0 < N) (m0 : 0 < m) (M0 : 0 < M) :
    ∃ y T g₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 < g₀ ∧ ∀ l, 0 < l → l ≤ 1 → l * √(∑ k, (ρ k * ‖d‖) ^ 2) ≤ g₀ → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ → Steady (fun k => l * ρ k) l N m M Φ → ¬ Hardly (area κ) (turned f) (seen Φ) T y := by
  obtain ⟨γ, γ0, low, gaps⟩ := Litwaves.apart_by (s := Finset.univ) (f := f) (fun k _ => pos k) fun k _ l _ => diff k l
  have high : ∀ k, f k ≤ ∑ k, f k := fun k => Finset.single_le_sum (fun k _ => (pos k).le) (Finset.mem_univ k)
  have top0 : 0 ≤ ∑ k, f k := Finset.sum_nonneg fun k _ => (pos k).le
  set S := most γ N ρ d with hS
  have S0 : 0 ≤ S := by
    rw [hS, most]
    exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) N0.le) (mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (Finset.sum_nonneg fun _ _ => by positivity))
  have a0 : 0 ≤ Dipoles.reach fun _ : Unit => d := Real.sqrt_nonneg _
  obtain ⟨y, g₀, T₀, y0, g₀0, T₀0, moves⟩ := must_dipole.{u} (h := h) (d := d) (a := Dipoles.reach fun _ : Unit => d) (K := 2 * √S) (A := Dipoles.reach (fun _ : Unit => d) * (4 / γ * √S)) (L := Dipoles.reach (fun _ : Unit => d) * (2 * (∑ k, f k) * √S)) (s := 1) (σ := min 1 (2 * m / M) * m / 4) apart a0 (by positivity) (by positivity) (by positivity) one_pos (by positivity)
  refine ⟨y, max T₀ 1, g₀, y0, lt_max_of_lt_left T₀0, g₀0, fun l l0 l1 lg E Φ true_ st => ?_⟩
  have lit := real_lit (h := h) (T := max T₀ 1) (s := 1) st.tame st.one true_ (forward group hh) self sym γ0 (fun k => low k (Finset.mem_univ k)) high (fun k l kl => gaps k (Finset.mem_univ k) l (Finset.mem_univ l) kl) top0 S0 (strength_le γ0 l0 l1 ρ d st.few) (mul_nonneg l0.le (Real.sqrt_nonneg _)) (single_le l ρ le_rfl) one_pos (le_max_right _ _)
  refine moves (area κ) _ R _ _ _ E _ _ _ (field fun k => l * ρ k) _ lit (push_field sym _) lg (le_max_left _ _) ?_
  have fm : Continuous (field fun k => l * ρ k) := by unfold field felt; fun_prop
  exact not_weak m0 M0 ((measurable_const.min (measurable_norm.comp fm.measurable)).mul ((seen_meas st.one.summable).norm.measurable.pow_const 2)).aestronglyMeasurable st.low st.adds st.high

omit [Fintype κ] [DecidableEq κ] in
/-- The energy of the matter is its own adjoint, because its law keeps the length. -/
theorem self_energy [FiniteDimensional ℂ W] (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) : adjoint h = h := by
  obtain ⟨h', s', hh'⟩ := Boxlaw.matter cont group
  have e : h = h' := ContinuousLinearMap.ext fun w => by
    have u := (hh w 0).unique (hh' w 0)
    exact (R 0).symm.injective (smul_right_injective W Complex.I_ne_zero u)
  rw [e]
  exact ((eq_adjoint_iff h' h').mpr s').symm

/-- **A strength of single quanta that is weak enough.** -/
theorem weak_enough {y T g₀ G l₀ : ℝ} (y0 : 0 < y) (T0 : 0 < T) (g₀0 : 0 < g₀) (G0 : 0 ≤ G) (l₀0 : 0 < l₀) : ∃ l₁, 0 < l₁ ∧ ∀ l, 0 < l → l ≤ l₁ → l ≤ l₀ ∧ l ≤ 1 ∧ l * G ≤ g₀ ∧ 4 * (l * G * T) ≤ y := by
  have a : 0 < g₀ / (G + 1) := by positivity
  have b : 0 < y / (4 * ((G + 1) * T)) := by positivity
  refine ⟨min (min l₀ 1) (min (g₀ / (G + 1)) (y / (4 * ((G + 1) * T)))), lt_min (lt_min l₀0 one_pos) (lt_min a b), fun l l0 le => ?_⟩
  have h1 := (le_min_iff.mp le).1
  have h2 := (le_min_iff.mp le).2
  have h3 := (le_min_iff.mp h2).1
  have h4 := (le_min_iff.mp h2).2
  rw [le_div_iff₀ (by positivity)] at h3 h4
  have lT : 0 < l * T := mul_pos l0 T0
  exact ⟨(le_min_iff.mp h1).1, (le_min_iff.mp h1).2, by nlinarith, by nlinarith⟩

/-- **Time out of a state without time, and the matter changes in it.** For every small enough strength `l` of single quanta there is a solution `Φ` of the equation without time in which the light shows a time for the matter. The error of Schrödinger's equation goes to zero with `l`. The change `y` and the time `T` do not depend on `l`. -/
theorem time_from_light [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ y T G l₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shown f R d (fun k => l * ρ k) E Φ (l * G) T y := by
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, states⟩ := weak_states pos diff cont group d ρ some
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh (self_energy cont group hh) sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) l₀0
  refine ⟨y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, -, true_, st⟩ := states l l0 e1
  exact ⟨E, Φ, shown cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym st.one true_ (mul_nonneg l0.le (Real.sqrt_nonneg _)) (single_le l ρ le_rfl) y0 (change l l0 e2 e3 E Φ true_ st) e4⟩

/-- **Every solution with a field of this size shows the time and the change.** `Steady` says that the field of the light at the matter has a mean square of at least `m`, and bounds the numbers of quanta and the fourth power of the field. For every small enough strength `l` of single quanta there are such solutions of the equation without time, and in every one of them the light shows a time in which the matter changes by a fixed amount. Without the bound `m` this would be wrong: in the state with the lowest energy the change goes to zero with `l`. -/
theorem every_shown [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ N m M y T G l₀ : ℝ, 0 < m ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ →
      (∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ ∧ Steady (fun k => l * ρ k) l N m M Φ) ∧
      ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ → Steady (fun k => l * ρ k) l N m M Φ → Shown f R d (fun k => l * ρ k) E Φ (l * G) T y := by
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, states⟩ := weak_states pos diff cont group d ρ some
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh (self_energy cont group hh) sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) l₀0
  refine ⟨N, m, M, y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, m0, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, -, true_, st⟩ := states l l0 e1
  exact ⟨⟨E, Φ, true_, st⟩, fun E Φ true_ st => shown cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym st.one true_ (mul_nonneg l0.le (Real.sqrt_nonneg _)) (single_le l ρ le_rfl) y0 (change l l0 e2 e3 E Φ true_ st) e4⟩

omit [DecidableEq κ] in
/-- If the matter in the universe hardly changes, then the matter without the size hardly changes. -/
theorem still_floor {Φ : (κ →₀ ℕ) → W} (adds : Summable fun n => ‖Φ n‖ ^ 2) (i : ℕ) {T y : ℝ} (still : Hardly (area κ) (turned f) (seen fun n => floor i (Φ n)) T y) : Hardly (area κ) (turned f) (seen Φ) T y := fun u u0 uT => (still u u0 uT).mono fun z => by
  unfold gone own
  rw [seen_floor adds, seen_floor adds, step_floor]

/-- **One solution with the energy zero.** -/
theorem shown_floor (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) {d : W →L[ℂ] W} (sym : adjoint d = d) {l : ℝ} (l0 : 0 < l) (ρ : κ → ℝ) {e T y : ℝ} {i : ℕ} {Φ : (κ →₀ ℕ) → W} (adds : Summable fun n => ‖Φ n‖ ^ 2) (one : HasSum (fun n => ‖floor i (Φ n)‖ ^ 2) 1) (h : Timeless f (sizes (later e R)) (fun k => ((l * ρ k : ℝ) : ℂ) • beside (κ := Unit) d) 0 fun n => floor i (Φ n)) (y0 : 0 < y) (moves : ¬ Hardly (area κ) (turned f) (seen Φ) T y) (small : 4 * (l * √(∑ k, (ρ k * ‖d‖) ^ 2) * T) ≤ y) :
    Shown f (sizes (later e R)) (beside d) (fun k => l * ρ k) 0 (fun n => floor i (Φ n)) (l * √(∑ k, (ρ k * ‖d‖) ^ 2)) T (y / 2) := by
  have start' : ∀ w, later e R 0 w = w := fun w => by rw [Strongstate.later_at, start]; simp [turn]
  have sym' : adjoint (beside (κ := Unit) d) = beside d := by rw [Atomlight.beside_star, sym]
  exact shown (Lawstands.field_cont (later_cont cont e)) (Alwaysmoves.law_start start') sym' one h (mul_nonneg l0.le (Real.sqrt_nonneg _)) (single_le l ρ (Atomlight.beside_norm d)) y0 (fun still => moves (still_floor adds i still)) small

/-- **The same in a closed universe whose whole energy is zero.** The universe has a size, light and matter. The energy of the size is that of `Populated.sizes`: it is negative. The constant energy `e` is at most one, and it is chosen for each `l`. The state `Ψ` of the whole solves "energy times state = zero", so it does not change at all. The matter that is found along the course of the light follows Schrödinger's equation, and it changes. -/
theorem time_in_universe [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ y T G l₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside d) (fun k => l * ρ k) 0 Ψ (l * G) T y := by
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, states⟩ := weak_universe pos diff cont group d ρ some
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh (self_energy cont group hh) sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) l₀0
  refine ⟨y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, i, e, -, -, small, true_, st, true', st'⟩ := states l l0 e1
  refine ⟨e, i, fun n => floor i (Φ n), small, fun n => ⟨Φ n, rfl⟩, ?_⟩
  exact shown_floor cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym l0 ρ st.one.summable st'.one true' y0 (change l l0 e2 e3 E Φ true_ st) e4

#print axioms shown
#print axioms strength_le
#print axioms single_le
#print axioms all_change
#print axioms self_energy
#print axioms weak_enough
#print axioms time_from_light
#print axioms every_shown
#print axioms still_floor
#print axioms shown_floor
#print axioms time_in_universe
end Timeandchange
