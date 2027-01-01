import Lawcourse

/- **One state that never changes fixes the law of the atom and the light.** `Onlylaw` showed that the energy of another law cannot take the state to zero, and `Lawcourse` joined this to Schrödinger's equation along the light. Here both are applied to the solutions with many quanta of `Everyrate`. `fixes` holds for all of them with one number `C`. `own_law` and, in a closed universe with the energy zero, `law_in_universe` join it to the time that the light shows and to the change of the atom. The atom has two levels. The other laws may have any rates of the waves, any energy of the atom and, for each wave, any quantity of the atom that acts on it and has no part that is alike on both levels. -/
namespace Ownlaw
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open OneTime (turn)
open Waveclocks (energy Field beside)
open Portrait (area)
open Asklight (acts seen push rest)
open Lightclock (turned Timeless)
open Populated (sizes)
open Anymatter (floor)
open Strongstate (later)
open Zeroenergy (floor_norm)
open Lawstands (Two)
open Pairsums Lightforce Courses Forcestates Weaklight Weakuniverse Onedipole Timeandchange Ownpace Ratespread Fieldrules Tamerules Everyrate Threeways Lawsteps Onlylaw Lawcourse

section two
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem dot_none {x : Fin 3 → ℝ} (h : dot x x = 0) : x = 0 := by
  rw [dot] at h
  refine three ?_ ?_ ?_ <;> · show _ = (0 : ℝ); nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

/-- If the energy and the coupling are not parallel, no state of the atom is left alone by both. -/
theorem parted (S : Ways W) (a : ℝ) {η δ : Fin 3 → ℝ} (apart : cross η δ ≠ 0) : Apart ((a : ℂ) • 1 + S.mix η) (S.mix δ) := fun q one ⟨c, hc⟩ ⟨s, hs⟩ => by
  have h1 : S.mix η q = (c - a) • q := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, one_apply] at hc
    rw [sub_smul, ← hc, add_sub_cancel_left]
  have z : (2 * Complex.I) • S.mix (cross η δ) q = 0 := by
    have := congrArg (fun T : W →L[ℂ] W => T q) (mix_apart S η δ)
    simp only [ContinuousLinearMap.sub_apply, mul_apply, ContinuousLinearMap.smul_apply, hs, h1, map_smul] at this
    rw [← this, smul_comm, sub_self]
  have z' := (smul_eq_zero.mp z).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have b := congrArg (fun T : W →L[ℂ] W => T q) (both S (cross η δ) (cross η δ))
  simp only [ContinuousLinearMap.add_apply, mul_apply, ContinuousLinearMap.smul_apply, one_apply, z', map_zero, add_zero] at b
  have q0 : q ≠ 0 := fun e => by rw [e, norm_zero] at one; exact zero_ne_one one
  have d := (smul_eq_zero.mp b.symm).resolve_right q0
  have d' : dot (cross η δ) (cross η δ) = 0 := by exact_mod_cast (mul_eq_zero.mp d).resolve_left two_ne_zero
  exact apart (dot_none d')

end two

variable {κ W : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f ρ : κ → ℝ} {η δ : Fin 3 → ℝ} {l N m : ℝ} {Φ : (κ →₀ ℕ) → W}

omit [DecidableEq κ] in
theorem energy_mixed (a b : ℝ) (g g' : κ → ℝ) (n : κ →₀ ℕ) : energy (fun k => a * g k + b * g' k) n = a * energy g n + b * energy g' n := by
  rw [energy, energy, energy, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem more_rules : More (rules : Rules κ W _) where
  scale _ _ _ := States.same (funext fun _ => rfl)
  unit _ := States.same (funext fun _ => rfl)
  mixed a b g g' v := States.same (funext fun n => by
    show (energy (fun k => a * g k + b * g' k) n : ℂ) • v.parts n = (a : ℂ) • (energy g n : ℂ) • v.parts n + (b : ℂ) • (energy g' n : ℂ) • v.parts n
    rw [energy_mixed]
    push_cast
    module)

/-- A solution with many quanta in every wave, in the words of `Lawsteps`. -/
noncomputable def lit (S : Ways W) {a E : ℝ} (N0 : 0 ≤ N) (l0 : 0 < l) (l1 : l ≤ 1) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - ((a : ℂ) • 1 + S.mix η) (Φ n) = acts (fun k => ((l * ρ k : ℝ) : ℂ) • S.mix δ) Φ n) (r : Rich l N m Φ) : Lit (rules : Rules κ W _) S f ρ η δ (√(2 * N) + 1) (√m) := by
  have more : √N ≤ √(2 * N) := Real.sqrt_le_sqrt (by linarith)
  have root : √N ≤ √(2 * N) + 1 := by linarith
  have back : ∀ k i, l ^ 2 * Pairsums.len (Pairsums.up i (Pairsums.down k Φ)) ≤ √(2 * N) := fun k i => (r.back k i).trans (Real.sqrt_le_sqrt (by linarith))
  exact
  { l := l, E := E - a, Φ := make Φ r.tame, l0 := l0, l1 := l1
    one := by rw [size]; exact r.len
    solves := by
      have s := solved (mix_star S δ) r.tame plain
      have e : (rules : Rules κ W _).on ((a : ℂ) • 1 + S.mix η) (make Φ r.tame) = (a : ℂ) • make Φ r.tame + (rules : Rules κ W _).on (S.mix η) (make Φ r.tame) := by rw [Rules.on_add, more_rules.scale, more_rules.unit]
      rw [whole_at, e] at s
      rw [whole_at, ← s]
      push_cast
      module
    few := fun k => by rw [size]; exact (r.down k).trans root
    few' := fun k => by rw [size]; exact (r.up k).trans root
    oo := fun i k => by rw [size]; exact (r.twice k i).trans root
    io := fun i k => by rw [size]; exact (r.back k i).trans root
    oi := fun i k => by
      rw [(rules : Rules κ W _).out_into i k]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg l)).trans ?_
      have a1 : l ^ 2 * ‖(rules : Rules κ W _).into k ((rules : Rules κ W _).out i (make Φ r.tame))‖ ≤ √(2 * N) := by rw [size]; exact back i k
      have a2 : ‖if i = k then make Φ r.tame else 0‖ ≤ 1 := by
        split
        · rw [size]; exact r.len.le
        · rw [norm_zero]; exact zero_le_one
      have l2 : l ^ 2 ≤ 1 := pow_le_one₀ l0.le l1
      rw [mul_add]
      exact add_le_add a1 ((mul_le_mul l2 a2 (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
    ii := fun i k => by
      rw [size]
      refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_add_of_nonneg_right zero_le_one)
      have b := much_up (r.tame.up k 1) i
      have c := much_up (r.tame 2) k
      rw [pow_zero, one_mul] at b
      have c' : much (0 + 1) (Pairsums.up k Φ) ≤ 2 * much 2 Φ := by simpa using c
      show (l ^ 2 * Pairsums.len (Pairsums.up i (Pairsums.up k Φ))) ^ 2 ≤ 2 * N
      rw [mul_pow, ← much_zero, ← pow_mul]
      have := mul_le_mul_of_nonneg_left (b.trans c') (by rw [pow_mul]; positivity : 0 ≤ l ^ (2 * 2))
      have two : l ^ (2 * 2) * much 2 Φ ≤ N := r.two
      linarith
    low := fun k => by rw [size]; exact r.low l0 k
    low' := fun k => by
      rw [size]
      refine (r.low l0 k).trans (mul_le_mul_of_nonneg_left ?_ l0.le)
      refine (pow_le_pow_iff_left₀ (len_nonneg _) (len_nonneg _) two_ne_zero).mp ?_
      show _ ≤ Pairsums.len (Pairsums.up k Φ) ^ 2
      rw [len_up k r.tame]
      exact le_add_of_nonneg_right (sq_nonneg _) }

/-- **The atom obeys another law.** Its own energy is `a + S.mix A.m`, the waves have the rates `A.g`, and `l * S.mix (A.D k)` acts on the wave `k`. In the light of `Φ` it follows Schrödinger's equation with this law up to a rest with a mean square of at most `Δ ^ 2`. -/
def Obeys (S : Ways W) (l : ℝ) (A : Law κ) (Φ : (κ →₀ ℕ) → W) (Δ : ℝ) : Prop := ∃ (a : ℝ) (R' : ℝ → W ≃ₗᵢ[ℂ] W) (r' : (κ → ℂ) → W) (E' : ℝ), (∀ w t, HasDerivAt (fun t => (R' t).symm w) (Complex.I • (R' t).symm (((a : ℂ) • 1 + S.mix A.m) w)) t) ∧ Course (area κ) (turned A.g) R' (push fun k => (l : ℂ) • S.mix (A.D k)) (seen Φ) r' E' Δ

/-- **A law is `t` times the law with the rates `f`, the energy `η` and the couplings `ρ k * δ`**, up to `b` in every number. The rate of a wave counts as much as the wave acts on the atom. -/
structure Times (f ρ : κ → ℝ) (η δ : Fin 3 → ℝ) (A : Law κ) (t b : ℝ) : Prop where
  rate : ∀ k, |ρ k| * |A.g k - t * f k| ≤ b
  own : ∀ i, |A.m i - t * η i| ≤ b
  acts : ∀ k i, |A.D k i - t * (ρ k * δ i)| ≤ b

/-- **Every solution with many quanta fixes its law.** The numbers `C` and `l₀` serve for all solutions and all other laws. -/
theorem fixes (S : Ways W) (N0 : 0 ≤ N) (m0 : 0 < m) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (apart : cross η δ ≠ 0) (a : ℝ) (ρ : κ → ℝ) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - ((a : ℂ) • 1 + S.mix η) (Φ n) = acts (fun k => ((l * ρ k : ℝ) : ℂ) • S.mix δ) Φ n) → Rich l N m Φ →
      ∀ (A : Law κ) (Δ : ℝ), 0 ≤ Δ → Obeys S l A Φ Δ → ∃ t : ℝ, Times f ρ η δ A t (C * (Δ + l * |t|)) := by
  obtain ⟨C, l₀, C0, l₀0, law⟩ := one_law (G := (rules : Rules κ W _)) (S := S) (ρ := ρ) (K := √(2 * N) + 1) (m := √m) more_rules (by positivity) (Real.sqrt_pos.mpr m0) pos diff apart
  set M := ‖S.s 0‖ + ‖S.s 1‖ + ‖S.s 2‖
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  set Y := (∑ k, |ρ k|) * (|δ 0| + |δ 1| + |δ 2|)
  have R0 : 0 ≤ ∑ k, |ρ k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have M0 : 0 ≤ M := by positivity
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y := by positivity
  have n2 : n ≤ n ^ 2 := by
    rw [hn]
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  refine ⟨C * (2 + 2 * (n * M * Y)), min (min l₀ 1) (1 / (2 * (n * M * C + 1))), by positivity, lt_min (lt_min l₀0 one_pos) (by positivity), fun l l0 le E Φ plain r A Δ Δ0 ⟨a', R', r', E', gen, C'⟩ => ?_⟩
  have l1 := le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have le₀ := le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have weak : l * (n * M * C) ≤ 1 / 2 := by
    have k := le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at k
    linarith
  obtain ⟨t, h1, h2, h3⟩ := law (lit S N0 l0 l1 plain r) le₀ A (E' - a')
  set X := ‖does (rules : Rules κ W _) S A (lit S N0 l0 l1 plain r).l (E' - a') (lit S N0 l0 l1 plain r).Φ‖ with hX
  have X0 : 0 ≤ X := norm_nonneg _
  have md := missed_does S A l a' E' r.tame
  have X_ : X = Pairsums.len (missed A.g ((a' : ℂ) • 1 + S.mix A.m) (fun k => (l : ℂ) • S.mix (A.D k)) E' Φ) := by
    rw [md, ← size]
    rfl
  set B := |t| * Y + C * X with hB
  have B0 : 0 ≤ B := by positivity
  have D_ : ∀ k i, |A.D k i| ≤ B := fun k i => by
    have e : A.D k i = t * (ρ k * δ i) + (A.D k i - t * (ρ k * δ i)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h3 k i))
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)) ?_ (abs_nonneg _) R0) (abs_nonneg t)
    have a0 := abs_nonneg (δ 0); have a1 := abs_nonneg (δ 1); have a2 := abs_nonneg (δ 2)
    exact match i with
    | 0 => by linarith
    | 1 => by linarith
    | 2 => by linarith
  have hg : ∑ k, ‖(l : ℂ) • S.mix (A.D k)‖ ^ 2 ≤ (n * (l * (B * M))) ^ 2 := by
    have each : ∀ k, ‖(l : ℂ) • S.mix (A.D k)‖ ^ 2 ≤ (l * (B * M)) ^ 2 := fun k => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le]
      exact mul_le_mul_of_nonneg_left (mix_le (D_ k)) l0.le
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => each k).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, mul_pow n]
    exact mul_le_mul_of_nonneg_right n2 (sq_nonneg _)
  have small := misses gen (r.tame.sq.hasSum_iff.mpr (by rw [← len_sq, r.len, one_pow])) r.tame (by positivity : 0 ≤ n * (l * (B * M))) Δ0 hg C' (by rw [md]; exact States.good _)
  rw [← X_] at small
  have half : l * (n * M * C) * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right weak X0
  have e : n * (l * (B * M)) = n * M * Y * (l * |t|) + l * (n * M * C) * X := by rw [hB]; ring
  have t0 : 0 ≤ l * |t| := by positivity
  have done : X ≤ (2 + 2 * (n * M * Y)) * (Δ + l * |t|) := by
    have : 0 ≤ n * M * Y * Δ := by positivity
    linarith
  have last : C * X ≤ C * (2 + 2 * (n * M * Y)) * (Δ + l * |t|) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left done C0
  refine ⟨t, fun k => ?_, fun i => (h2 i).trans last, fun k i => (h3 k i).trans last⟩
  refine le_trans (le_of_eq ?_) ((h1 k).trans last)
  rw [← abs_mul]
  congr 1
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- The couplings `l * ρ k` times `S.mix δ` as couplings of a law. -/
theorem same_push (S : Ways W) (l : ℝ) (ρ : κ → ℝ) (δ : Fin 3 → ℝ) : (fun k => (l : ℂ) • S.mix fun i => ρ k * δ i) = fun k => ((l * ρ k : ℝ) : ℂ) • S.mix δ := funext fun k => by
  have e := mix_lin S (ρ k) 0 δ δ
  simp only [zero_mul, add_zero, Complex.ofReal_zero, zero_smul] at e
  rw [e, smul_smul, Complex.ofReal_mul]

omit [DecidableEq κ] in
/-- The true law is one of the laws that the atom obeys. -/
theorem true_law (S : Ways W) {R : ℝ → W ≃ₗᵢ[ℂ] W} {a g : ℝ} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((a : ℂ) • 1 + S.mix η) w)) t) (F : Follows f R (S.mix δ) (fun k => l * ρ k) Φ g) : Obeys S l ⟨f, η, fun k i => ρ k * δ i⟩ Φ g := by
  obtain ⟨r, E, c⟩ := F
  have e : push (fun k => ((l * ρ k : ℝ) : ℂ) • S.mix δ) = push fun k => (l : ℂ) • S.mix fun i => ρ k * δ i := by rw [same_push]
  rw [e] at c
  exact ⟨a, R, r, E, hh, c⟩

/-- **One state that never changes fixes the law of the atom and the light, up to the unit of time.** There are finitely many waves with pairwise different rates `f k > 0`. The atom has two levels, the energy `a + S.mix η`, and `l * ρ k * S.mix δ` acts on the wave `k`. `η` and `δ` are not parallel. For every small strength `l` of single quanta there is a solution of the equation without time in which the light shows a time, the atom changes in it, and the atom obeys the true law up to a rest of `l * G`. Now let the atom obey any other law of this form up to a rest of `Δ`, with other rates, another energy and another coupling to each wave. Then there is one number `t` such that this law is `t` times the true one, up to `C * (Δ + l * |t|)` in every number. `C` does not depend on `l` or on the other law. -/
theorem own_law [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (S : Ways W) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) {R : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {a : ℝ} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((a : ℂ) • 1 + S.mix η) w)) t) (apart : cross η δ ≠ 0) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ C y T G l₀ : ℝ, 0 ≤ C ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shown f R (S.mix δ) (fun k => l * ρ k) E Φ (l * G) T y ∧
      Follows f R (S.mix δ) (fun k => l * ρ k) Φ (l * G) ∧ ∀ (A : Law κ) (Δ : ℝ), 0 ≤ Δ → Obeys S l A Φ Δ → ∃ t : ℝ, Times f ρ η δ A t (C * (Δ + l * |t|)) := by
  obtain ⟨N, m, M, N', m', l₀, N0, m0, M0, m0', l₀0, states⟩ := rich_states pos diff cont group hh (S.mix δ) ρ some
  have self := self_energy cont group hh
  have ap := parted S a apart
  have sym := mix_star S δ
  obtain ⟨C, l₂, C0, l₂0, law⟩ := fixes S (le_max_right N' 0) m0' pos diff apart a ρ
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh self sym ap ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖S.mix δ‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) (lt_min l₀0 l₂0)
  refine ⟨C, y / 2, T, √(∑ k, (ρ k * ‖S.mix δ‖) ^ 2), l₁, C0, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, -, plain, true_, st, rich⟩ := states l l0 (e1.trans (min_le_left _ _))
  have g0 := mul_nonneg l0.le (Real.sqrt_nonneg (∑ k, (ρ k * ‖S.mix δ‖) ^ 2))
  have moves := change l l0 e2 e3 E Φ true_ st
  have rich' : Rich l (max N' 0) m' Φ := ⟨rich.len, rich.tame, fun k => (rich.few k).trans (le_max_left _ _), rich.two.trans (le_max_left _ _), rich.many⟩
  exact ⟨E, Φ, shown cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym st.one true_ g0 (single_le l ρ le_rfl) y0 moves e4, ⟨_, E, Lightclock.light_course st.one true_ (single_le l ρ le_rfl)⟩, law l l0 (e1.trans (min_le_right _ _)) E Φ plain rich'⟩

/-- **The atom in the closed universe obeys another law.** The law may also give another energy `e'` to the sizes of the universe. -/
def ObeysThere (S : Ways W) (l : ℝ) (A : Law κ) (Ψ : (κ →₀ ℕ) → Field Unit W) (Δ : ℝ) : Prop := ∃ (a e' : ℝ) (R' : ℝ → W ≃ₗᵢ[ℂ] W) (r' : (κ → ℂ) → Field Unit W) (E' : ℝ), (∀ w t, HasDerivAt (fun t => (R' t).symm w) (Complex.I • (R' t).symm (((a : ℂ) • 1 + S.mix A.m) w)) t) ∧ Course (area κ) (turned A.g) (sizes (later e' R')) (push fun k => beside (κ := Unit) ((l : ℂ) • S.mix (A.D k))) (seen Ψ) r' E' Δ

/-- **The same in the closed universe with the energy zero.** -/
theorem law_in_universe [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (S : Ways W) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) {R : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) {a : ℝ} (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((a : ℂ) • 1 + S.mix η) w)) t) (apart : cross η δ ≠ 0) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ C y T G l₀ : ℝ, 0 ≤ C ∧ 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e : ℝ) (i : ℕ) (Ψ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (∀ n, ∃ w, Ψ n = floor i w) ∧ Shown f (sizes (later e R)) (beside (S.mix δ)) (fun k => l * ρ k) 0 Ψ (l * G) T y ∧
      Follows f (sizes (later e R)) (beside (S.mix δ)) (fun k => l * ρ k) Ψ (l * G) ∧ ∀ (A : Law κ) (Δ : ℝ), 0 ≤ Δ → ObeysThere S l A Ψ Δ → ∃ t : ℝ, Times f ρ η δ A t (C * (Δ + l * |t|)) := by
  obtain ⟨N, m, M, N', m', l₀, N0, m0, M0, m0', l₀0, states⟩ := rich_states pos diff cont group hh (S.mix δ) ρ some
  have self := self_energy cont group hh
  have ap := parted S a apart
  have sym := mix_star S δ
  obtain ⟨C, l₂, C0, l₂0, law⟩ := fixes S (le_max_right N' 0) m0' pos diff apart a ρ
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff group hh self sym ap ρ N0 m0 M0
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough (G := √(∑ k, (ρ k * ‖S.mix δ‖) ^ 2)) y0 T0 g₀0 (Real.sqrt_nonneg _) (lt_min l₀0 l₂0)
  refine ⟨C, y / 2, T, √(∑ k, (ρ k * ‖S.mix δ‖) ^ 2), l₁, C0, by positivity, T0, Real.sqrt_nonneg _, l₁0, fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 le
  obtain ⟨E, Φ, E0, plain, true_, st, rich⟩ := states l l0 (e1.trans (min_le_left _ _))
  obtain ⟨i, e, fits, near⟩ := Zeroenergy.size_fits E0
  have true' := Zeroenergy.none_left true_ fits
  rw [does_smul] at true'
  have st' := steady_floor st i
  have moves := change l l0 e2 e3 E Φ true_ st
  have rich' : Rich l (max N' 0) m' Φ := ⟨rich.len, rich.tame, fun k => (rich.few k).trans (le_max_left _ _), rich.two.trans (le_max_left _ _), rich.many⟩
  refine ⟨e, i, fun n => floor i (Φ n), near, fun n => ⟨Φ n, rfl⟩, shown_floor cont (fun w => (R 0).injective (by rw [← group, add_zero])) sym l0 ρ st.one.summable st'.one true' y0 moves e4, ⟨_, 0, Lightclock.light_course st'.one true' (single_le l ρ (Atomlight.beside_norm (S.mix δ)))⟩, fun A Δ Δ0 ⟨a', e', R', r', E', gen, C'⟩ => ?_⟩
  exact law l l0 (e1.trans (min_le_right _ _)) E Φ plain rich' A Δ Δ0 ⟨a', R', _, _, gen, course_floor st.one C'⟩

#print axioms dot_none
#print axioms parted
#print axioms energy_mixed
#print axioms more_rules
#print axioms fixes
#print axioms same_push
#print axioms true_law
#print axioms own_law
#print axioms law_in_universe
end Ownlaw
