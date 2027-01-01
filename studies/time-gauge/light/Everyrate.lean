import Ratesteps
import Ratespread

/- **The unchanging state fixes the rate of every wave that acts on the matter.** `Ownpace` fixed one common factor for all waves. Here each wave may get a wrong rate of its own. By `Ratespread` the matter follows Schrödinger's equation with the rates `f'` only if the quanta, counted with the weights `f' k - f k`, are nearly sharp. By `Ratesteps` they are not, if one of these waves acts on the matter: a sharp count would be a second conserved quantity beside the energy, and then the matter could not take up single quanta. `Rich` collects what is used of a solution. `rich_spread` holds for all such solutions with one number `c`, and `rich_states` finds them for every small strength of single quanta. The results are `every_rate` and, in a closed universe with the energy zero, `rates_in_universe`. -/
namespace Everyrate
open MeasureTheory ContinuousLinearMap
open Portrait (area)
open Asklight (acts seen push total raise_one)
open Lightclock (Timeless)
open Waveclocks (Field energy beside)
open Populated (sizes)
open Anymatter (floor)
open Strongstate (later)
open Zeroenergy (floor_norm)
open Geomcount Cutlight Cutstates Pairsums Lightforce Forcestates Weaklight Weakuniverse Onedipole Timeandchange Ownpace Ratespread Tamerules Ratesteps

section counts
variable {κ W : Type*} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] {u : (κ →₀ ℕ) → W}

/-- One quantum less in one wave. -/
theorem much_down {p : ℕ} (h : Upto (p + 1) u) (k : κ) : much p (down k u) ≤ much (p + 1) u := by
  refine ((h.down k).tsum_le_tsum (fun n => ?_) (h.comp_injective (raise_one k))).trans (tsum_comp_le_tsum_of_inj h (fun _ => by positivity) (raise_one k))
  simp only [Function.comp_apply, down_at]
  rw [root_sq, total_more]
  have a : ((total n + 1 : ℕ) : ℝ) ≤ (total n + 1 + 1 : ℕ) := by exact_mod_cast Nat.le_succ _
  have b : ((n k + 1 : ℕ) : ℝ) ≤ (total n + 1 + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Asklight.le_total n k)).trans (Nat.le_succ _)
  calc _ ≤ ((total n + 1 + 1 : ℕ) : ℝ) ^ p * (((total n + 1 + 1 : ℕ) : ℝ) * ‖u (n + Finsupp.single k 1)‖ ^ 2) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- **Many quanta in every wave**, for the strength `l` of single quanta: in each wave the mean number is between `m / l ^ 2` and `N / l ^ 2`, and the mean square of the number of all quanta is at most `N / l ^ 4`. -/
structure Rich (l N m : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop where
  len : len Φ = 1
  tame : Tame Φ
  few : ∀ k, l ^ 2 * (quanta Φ k + 1) ≤ N
  two : l ^ 4 * much 2 Φ ≤ N
  many : ∀ k, m ≤ l ^ 2 * quanta Φ k

variable {l N m : ℝ} {Φ : (κ →₀ ℕ) → W}

theorem Rich.down (r : Rich l N m Φ) (k : κ) : l * Pairsums.len (Pairsums.down k Φ) ≤ √N := Real.le_sqrt_of_sq_le (by
  rw [mul_pow, len_down]
  have := r.few k
  have a := mul_le_mul_of_nonneg_left (by linarith : quanta Φ k ≤ quanta Φ k + 1) (sq_nonneg l)
  exact a.trans this)

theorem Rich.low (r : Rich l N m Φ) (l0 : 0 < l) (k : κ) : √m ≤ l * Pairsums.len (Pairsums.down k Φ) := Real.sqrt_le_iff.mpr ⟨mul_nonneg l0.le (len_nonneg _), by
  rw [mul_pow, len_down]
  exact r.many k⟩

theorem Rich.twice (r : Rich l N m Φ) (k i : κ) : l ^ 2 * Pairsums.len (Pairsums.down i (Pairsums.down k Φ)) ≤ √N := Real.le_sqrt_of_sq_le (by
  rw [mul_pow, ← much_zero, ← pow_mul]
  exact (mul_le_mul_of_nonneg_left ((much_down (r.tame.down k 1) i).trans (much_down (r.tame 2) k)) (by rw [pow_mul]; positivity)).trans r.two)

variable [DecidableEq κ]

theorem Rich.up (r : Rich l N m Φ) (k : κ) : l * Pairsums.len (Pairsums.up k Φ) ≤ √N := Real.le_sqrt_of_sq_le (by
  rw [mul_pow, len_up k r.tame, len_down, r.len, one_pow]
  exact r.few k)

omit [DecidableEq κ] in
theorem Rich.back (r : Rich l N m Φ) (k i : κ) : l ^ 2 * Pairsums.len (Pairsums.up i (Pairsums.down k Φ)) ≤ √N := Real.le_sqrt_of_sq_le (by
  have a := much_up (r.tame.down k 1) i
  rw [pow_zero, one_mul] at a
  rw [mul_pow, ← much_zero, ← pow_mul]
  exact (mul_le_mul_of_nonneg_left (a.trans (much_down (r.tame 2) k)) (by rw [pow_mul]; positivity)).trans r.two)

end counts

section spread
variable {κ W : Type*} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Φ : (κ →₀ ℕ) → W}

theorem energy_scale (w : κ → ℝ) (b : ℝ) (n : κ →₀ ℕ) : energy (fun k => b * w k) n = b * energy w n := by
  rw [energy, energy, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem spread_scale (w : κ → ℝ) (a b : ℝ) : spread (fun k => b * w k) (b * a) Φ = |b| * spread w a Φ := by
  have e : counted (fun k => b * w k) (b * a) Φ = (b : ℂ) • counted w a Φ := funext fun n => by
    show ((energy (fun k => b * w k) n - b * a : ℝ) : ℂ) • Φ n = (b : ℂ) • ((energy w n - a : ℝ) : ℂ) • Φ n
    rw [energy_scale, smul_smul]
    congr 1
    push_cast
    ring
  rw [spread, e, len_smul, Complex.norm_real, Real.norm_eq_abs, spread]

variable [DecidableEq κ] [CompleteSpace W] [FiniteDimensional ℂ W] {f ρ : κ → ℝ} {h d : W →L[ℂ] W}

/-- **No weighted number of quanta is sharp, if one of its waves acts on the matter.** The number `c` serves for all small `l`, for all solutions with many quanta, for all weights `w` and for all values `a`. -/
theorem rich_spread (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (N : ℝ) {m : ℝ} (m0 : 0 < m) :
    ∃ c l₀ : ℝ, 0 < c ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ n) → Rich l N m Φ →
      ∀ (w : κ → ℝ) (a : ℝ) (k : κ), ρ k ≠ 0 → c * |w k| ≤ spread w a Φ := by
  obtain ⟨b, M, b0, full⟩ := Tamerules.full (κ := κ) apart
  have each : ∀ j, ∃ δ, 0 < δ ∧ (ρ j ≠ 0 → ∀ s : Sample (rules : Fieldrules.Rules κ W _) f ρ h d (√N) (√m) j, δ ≤ s.l + s.miss) := fun j => by
    by_cases rj : ρ j = 0
    · exact ⟨1, one_pos, fun no => absurd rj no⟩
    · obtain ⟨δ, δ0, k⟩ := never_sharp self sym (Real.sqrt_nonneg N) (Real.sqrt_pos.mpr m0) pos diff rj b0 full
      exact ⟨δ, δ0, fun _ => k⟩
  choose δ δ0 far using each
  by_cases empty : Nonempty κ
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ _ _ _ _ k => absurd ⟨k⟩ empty⟩
  obtain ⟨j₀, least⟩ := Finite.exists_min δ
  refine ⟨δ j₀ / 2, min 1 (δ j₀ / 2), half_pos (δ0 _), lt_min one_pos (half_pos (δ0 _)), fun l l0 le E Φ plain r w a k rk => ?_⟩
  obtain ⟨j, hj, big⟩ := Finset.exists_max_image (Finset.univ.filter fun k => ρ k ≠ 0) (fun k => |w k|) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rk⟩⟩
  have rj := (Finset.mem_filter.mp hj).2
  have most : ∀ k, ρ k ≠ 0 → |w k| ≤ |w j| := fun k hk => big k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have s0 : 0 ≤ spread w a Φ := len_nonneg _
  by_cases wj : w j = 0
  · have : |w k| ≤ 0 := by simpa [wj] using most k rk
    rw [le_antisymm this (abs_nonneg _), mul_zero]
    exact s0
  have p : 0 < |w j| := abs_pos.mpr wj
  let s : Sample (rules : Fieldrules.Rules κ W _) f ρ h d (√N) (√m) j :=
    { l := l, E := E, c := (w j)⁻¹ * a, w := fun k => (w j)⁻¹ * w k, Φ := make Φ r.tame, l0 := l0, l1 := le.trans (min_le_left _ _)
      one := by rw [size]; exact r.len.le
      solves := solved sym r.tame plain
      wj := inv_mul_cancel₀ wj
      wk := fun k hk => by rw [abs_mul, abs_inv, inv_mul_le_one₀ p]; exact most k hk
      few := fun k => by rw [size]; exact r.down k
      few' := fun k => by rw [size]; exact r.up k
      two := fun k i => by rw [size]; exact r.twice k i
      two' := fun k i => by rw [size]; exact r.back k i
      low := by rw [size]; exact r.low l0 j }
  have m1 : s.miss = |w j|⁻¹ * spread w a Φ := by
    rw [← abs_inv, ← spread_scale, spread]
    refine (size _).trans (congrArg _ (funext fun n => ?_))
    show (energy (fun k => (w j)⁻¹ * w k) n : ℂ) • Φ n - (((w j)⁻¹ * a : ℝ) : ℂ) • Φ n = ((energy (fun k => (w j)⁻¹ * w k) n - (w j)⁻¹ * a : ℝ) : ℂ) • Φ n
    rw [← sub_smul, ← Complex.ofReal_sub]
  have k1 := far j rj s
  rw [m1] at k1
  have k2 := least j
  have k3 : l ≤ δ j₀ / 2 := le.trans (min_le_right _ _)
  have k4 : δ j₀ / 2 ≤ |w j|⁻¹ * spread w a Φ := by
    have : s.l = l := rfl
    linarith
  rw [inv_mul_eq_div, le_div_iff₀ p] at k4
  exact (mul_le_mul_of_nonneg_left (most k rk) (half_pos (δ0 _)).le).trans k4

end spread

universe u
variable {κ : Type u} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **Solutions with many quanta in every wave**, for every small strength `l` of single quanta, with numbers that do not depend on `l`. They are the solutions of `Weaklight.weak_light`. -/
theorem rich_states [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (d : W →L[ℂ] W) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ N m M N' m' l₀ : ℝ, 0 < N ∧ 0 < m ∧ 0 < M ∧ 0 < m' ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), 0 ≤ E ∧ (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ n) ∧ Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ ∧ Steady (fun k => l * ρ k) l N m M Φ ∧ Rich l N' m' Φ := by
  have e0 : (0 : ℝ) < 1 / 2 := by norm_num
  have e1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, l₀1, all⟩ := weak_light pos diff cont group hh d ρ some e0 e1
  obtain ⟨γ, γ0, low, -⟩ := Litwaves.apart_by (s := Finset.univ) (f := f) (fun k _ => pos k) fun k _ l _ => diff k l
  obtain ⟨C, C0, large⟩ := much_all (B := 0) γ0 (fun k => low k (Finset.mem_univ k)) e0 e1 h (fun k => ((ρ k : ℝ) : ℂ) • d) le_rfl
  have d0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set v : κ → ℝ := fun k => (1 - 1 / 2) * (1 / (8 / (1 / 2) * Fintype.card κ * f k)) with hv
  have v0 : ∀ k, 0 < v k := fun k => by have := pos k; simp only [hv]; positivity
  obtain ⟨j, least⟩ := Finite.exists_min v
  refine ⟨N, m, M, max N C, v j / 2, min l₀ (v j / 2), N0, m0, M0, half_pos (v0 j), lt_min l₀0 (half_pos (v0 j)), fun l l0 le => ?_⟩
  have small := le.trans (min_le_left _ _)
  have l1 := small.trans l₀1
  have l2 : 0 < l ^ 2 := by positivity
  have unit : l ^ 2 * (1 / l ^ 2) = 1 := mul_one_div_cancel l2.ne'
  obtain ⟨E, Φ, lowE, hE, plain, true_, s, st⟩ := all l l0 small
  have E0 : 0 ≤ E := le_trans (by norm_num; positivity) lowE
  have m2 := large _ (weaker l0 l1 ρ d) (1 / l ^ 2) ((one_le_div l2).mpr (pow_le_one₀ l0.le l1)) E Φ s plain hE (by linarith)
  refine ⟨E, Φ, E0, plain, true_, st, st.len, st.tame, fun k => (st.few k).trans (le_max_left _ _), ?_, fun k => ?_⟩
  · refine (mul_le_mul_of_nonneg_left m2 (by positivity)).trans (le_trans (le_of_eq ?_) (le_max_right N C))
    calc l ^ 4 * (C * (1 / l ^ 2) ^ 2) = C * (l ^ 2 * (1 / l ^ 2)) ^ 2 := by ring
      _ = C := by rw [unit, one_pow, mul_one]
  · have a := mul_le_mul_of_nonneg_left (s.plenty e0 e1 k) l2.le
    have b : l ^ 2 * ((1 - 1 / 2) * (1 / l ^ 2 / (8 / (1 / 2) * Fintype.card κ * f k))) = v k * (l ^ 2 * (1 / l ^ 2)) := by simp only [hv]; ring
    rw [b, unit, mul_one] at a
    have c : l ^ 2 ≤ v j / 2 := (by nlinarith : l ^ 2 ≤ l).trans (le.trans (min_le_right _ _))
    have := least k
    linarith

/-- **The rest is the spread, up to `g`.** In any solution of the equation without time, let the light run with any rates `f'`. For every number `a` Schrödinger's equation holds with a rest of at most `g` and the spread around `a`. And if it holds with a rest of at most `δ`, the spread around some `a` is at most `g + δ`. -/
theorem rest_is_spread (cont : ∀ w, Continuous fun t => R t w) {d : W →L[ℂ] W} {r : κ → ℝ} {E g : ℝ} {Φ : (κ →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (t : Tame Φ) (g0 : 0 ≤ g) (true_ : Timeless f R (fun k => (r k : ℂ) • d) E Φ) (hg : ∑ k, ‖(r k : ℂ) • d‖ ^ 2 ≤ g ^ 2) (f' : κ → ℝ) :
    (∀ a, Follows f' R d r Φ (g + spread (fun k => f' k - f k) a Φ)) ∧ ∀ δ, 0 ≤ δ → Follows f' R d r Φ δ → ∃ a, spread (fun k => f' k - f k) a Φ ≤ g + δ :=
  ⟨fun a => ⟨_, _, rest_from one t g0 true_ hg f' a⟩, fun _ δ0 F => rests_apart cont t g0 δ0 ⟨_, E, Lightclock.light_course one true_ hg⟩ F⟩

/-- **The unchanging state fixes the rate of every wave that acts on the matter.** There are finitely many waves with pairwise different frequencies `f k > 0`, and matter with finitely many levels that takes part in the interaction as a whole (`Apart`). For every small strength `l` of single quanta there is a solution of the equation without time in which the light shows a time and the matter changes in it. The matter follows Schrödinger's equation in the light with the true frequencies, with a rest of at most `l * G`. Now let the light run with any other rates `f'`. Then the rest is at least `c * |f' k - f k| - l * G` for every wave `k` that acts on the matter. The number `c > 0` does not depend on `l`, on `f'` or on `k`. -/
theorem every_rate [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ c y T G l₀ : ℝ, 0 < c ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shown f R d (fun k => l * ρ k) E Φ (l * G) T y ∧
      Follows f R d (fun k => l * ρ k) Φ (l * G) ∧ ∀ f' δ, 0 ≤ δ → Follows f' R d (fun k => l * ρ k) Φ δ → ∀ k, ρ k ≠ 0 → c * |f' k - f k| - l * G ≤ δ := by
  obtain ⟨N, m, M, N', m', l₀, N0, m0, M0, m0', l₀0, states⟩ := rich_states pos diff cont group hh d ρ some
  have self := self_energy cont group hh
  obtain ⟨c, l₂, c0, l₂0, far⟩ := rich_spread pos diff self sym apart ρ N' m0'
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh self sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) (lt_min l₀0 l₂0)
  refine ⟨c, y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, c0, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, -, plain, true_, st, rich⟩ := states l l0 (e1.trans (min_le_left _ _))
  have g0 := mul_nonneg l0.le (Real.sqrt_nonneg (∑ k, (ρ k * ‖d‖) ^ 2))
  have moves := change l l0 e2 e3 E Φ true_ st
  refine ⟨E, Φ, shown cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym st.one true_ g0 (single_le l ρ le_rfl) y0 moves e4, ⟨_, E, Lightclock.light_course st.one true_ (single_le l ρ le_rfl)⟩, fun f' δ δ0 follows k rk => ?_⟩
  obtain ⟨a, ha⟩ := (rest_is_spread cont st.one st.tame g0 true_ (single_le l ρ le_rfl) f').2 δ δ0 follows
  have := far l l0 (e1.trans (min_le_right _ _)) E Φ plain rich (fun k => f' k - f k) a k rk
  linarith

/-- **The same in the closed universe with the energy zero.** One state that never changes says how fast each wave turns that acts on the matter. -/
theorem rates_in_universe [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {h d : W →L[ℂ] W} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (sym : adjoint d = d) (apart : Apart h d) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ c y T G l₀ : ℝ, 0 < c ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside d) (fun k => l * ρ k) 0 Ψ (l * G) T y ∧
      Follows f (sizes (later e R)) (beside d) (fun k => l * ρ k) Ψ (l * G) ∧ ∀ f' δ, 0 ≤ δ → Follows f' (sizes (later e R)) (beside d) (fun k => l * ρ k) Ψ δ → ∀ k, ρ k ≠ 0 → c * |f' k - f k| - l * G ≤ δ := by
  obtain ⟨N, m, M, N', m', l₀, N0, m0, M0, m0', l₀0, states⟩ := rich_states pos diff cont group hh d ρ some
  have self := self_energy cont group hh
  obtain ⟨c, l₂, c0, l₂0, far⟩ := rich_spread pos diff self sym apart ρ N' m0'
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh self sym apart ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖d‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) (lt_min l₀0 l₂0)
  refine ⟨c, y / 2, T, √(∑ k, (ρ k * ‖d‖) ^ 2), l₁, c0, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, E0, plain, true_, st, rich⟩ := states l l0 (e1.trans (min_le_left _ _))
  obtain ⟨i, e, fits, near⟩ := Zeroenergy.size_fits E0
  have true' := Zeroenergy.none_left true_ fits
  rw [does_smul] at true'
  have st' := steady_floor st i
  have g0 := mul_nonneg l0.le (Real.sqrt_nonneg (∑ k, (ρ k * ‖d‖) ^ 2))
  have moves := change l l0 e2 e3 E Φ true_ st
  refine ⟨e, i, fun n => floor i (Φ n), near, fun n => ⟨Φ n, rfl⟩, shown_floor cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym l0 ρ st.one.summable st'.one true' y0 moves e4, ⟨_, 0, Lightclock.light_course st'.one true' (single_le l ρ (Atomlight.beside_norm d))⟩, fun f' δ δ0 follows k rk => ?_⟩
  obtain ⟨a, ha⟩ := (rest_is_spread cont st.one st.tame g0 true_ (single_le l ρ le_rfl) f').2 δ δ0 (follows_floor st.one follows)
  have := far l l0 (e1.trans (min_le_right _ _)) E Φ plain rich (fun k => f' k - f k) a k rk
  linarith

#print axioms much_down
#print axioms Rich.down
#print axioms Rich.low
#print axioms Rich.twice
#print axioms Rich.up
#print axioms Rich.back
#print axioms energy_scale
#print axioms spread_scale
#print axioms rich_spread
#print axioms rich_states
#print axioms rest_is_spread
#print axioms every_rate
#print axioms rates_in_universe
end Everyrate
