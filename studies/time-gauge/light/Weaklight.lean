import Forcestates

/- **Weak single quanta and a field that keeps its size.** The matter feels the wave `k` through the operator `(λ ρ k) d`, where `λ` is the strength of single quanta. In `Forcestates` the interaction was fixed and the energy of the light was large. Here `λ` goes to zero and the energy of the light is `1 / λ ^ 2`. All bounds hold for every small `λ` with the same numbers. For this the bounds of `Forcestates` are shown once more, with numbers that serve for all interactions `A` that are not stronger than a given one `G` (`states_all`, `mean_all`, `much_all`). The result is `weak_light`, and in a shorter form `weak_states`. -/
namespace Weaklight
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
open Waveclocks (energy)
open Portrait (area)
open Geomcount Cutlight Cutstates Pairsums Lightforce Forcestates
open Asklight (acts seen total)
open Lightclock (Timeless)

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W} {γ : ℝ}

omit [CompleteSpace W] in
/-- A weaker interaction shifts the energy less. -/
theorem shift_mono (pos : ∀ k, 0 < f k) {A G : κ → W →L[ℂ] W} (weak : ∀ k, ‖A k‖ ≤ ‖G k‖) (c : ℝ) {ε : ℝ} (e0 : 0 < ε) : shift f A c ε ≤ shift f G c ε :=
  add_le_add_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (weak k) 2) (pos k).le) (part_pos _ e0).le) c

omit [CompleteSpace W] in
/-- What is enough energy for an interaction is enough for each weaker one. -/
theorem enough_mono (pos : ∀ k, 0 < f k) {A G : κ → W →L[ℂ] W} (weak : ∀ k, ‖A k‖ ≤ ‖G k‖) (c : ℝ) {ε : ℝ} (e0 : 0 < ε) : enough f A c ε ≤ enough f G c ε :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right (shift_mono pos weak c e0) c) (by norm_num)) e0.le

variable [DecidableEq κ]

/-- **Solutions for every large energy, with one bound for all weaker interactions.** As `Forcestates.bright_states`, but the number `X₀` serves for every interaction `A` that is not stronger than `G`. -/
theorem states_all [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (G : κ → W →L[ℂ] W) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ A : κ → W →L[ℂ] W, (∀ k, ‖A k‖ ≤ ‖G k‖) → ∀ X, X₀ ≤ X → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), (1 - ε) * ε / (32 * Fintype.card κ) * X ≤ E ∧ E ≤ top (Fintype.card κ) ε X ∧ (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) ∧ Timeless f R A E Φ ∧ Shines f ε X Φ := by
  obtain ⟨j, low⟩ := Finite.exists_min f
  set B := shift f G ‖h‖ ε + ‖h‖ with hB
  have B0 : 0 ≤ B := add_nonneg (shift_nonneg pos G (norm_nonneg h) e0) (norm_nonneg h)
  have d0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have fj := pos j
  have g0 : 0 < 1 - ε := by linarith
  set u := (1 - ε) * ε / (32 * Fintype.card κ) with hu
  have u0 : 0 < u := by positivity
  refine ⟨max (max 1 (enough f G ‖h‖ ε)) ((f j + 2 * B) / (2 * u)), (le_max_left _ _).trans (le_max_left _ _), fun A weak X hX => ?_⟩
  have X0 : 0 < X := one_pos.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  obtain ⟨E, Φ, one, plain, true_, many, hE, T, hT, rel, mean⟩ := Truestates.true_states pos cont group hh A e0 e1 X0 ((enough_mono pos weak _ e0).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hX)))
  have s : Shines f ε X Φ := ⟨one, many, ⟨T, hT, mean⟩, all_tame fj low plain one.summable mean.summable⟩
  refine ⟨E, Φ, ?_, hE, plain, true_, s⟩
  have less := shift_mono pos weak ‖h‖ e0
  have a := mul_le_mul_of_nonneg_left (s.plenty e0 e1 j) fj.le
  have b : f j * ((1 - ε) * (X / (8 / ε * Fintype.card κ * f j))) = 4 * (u * X) := by
    rw [hu]
    field_simp
    ring
  have c := (le_max_right _ _).trans hX
  rw [div_le_iff₀ (by positivity)] at c
  have d : quanta Φ j * f j ≤ T := by
    rw [quanta, ← tsum_mul_right]
    refine hasSum_le (fun n => ?_) ((quanta_adds s.tame j).mul_right (f j)).hasSum mean
    have := mul_le_mul_of_nonneg_right (Truecounts.energy_ge (f := f) (fun k => (pos k).le) n j) (sq_nonneg ‖Φ n‖)
    linarith
  linarith

/-- The mean square of the field grows at least in step with the energy `X`, with the same numbers for every interaction `A` that is not stronger than `G`. -/
theorem mean_all {ε : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) (e0 : 0 < ε) (e1 : ε < 1) (G : κ → W →L[ℂ] W) (r : κ → ℝ) (some : ∃ k, r k ≠ 0) :
    ∃ X₀ y : ℝ, 0 < y ∧ ∀ A : κ → W →L[ℂ] W, (∀ k, ‖A k‖ ≤ ‖G k‖) → ∀ X, X₀ ≤ X → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shines f ε X Φ → Timeless f R A E Φ → y * X ≤ ∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) := by
  obtain ⟨j, hj⟩ := some
  have d0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have fj : 0 < f j := γ0.trans_le (low j)
  set y := r j ^ 2 * ((1 - ε) * (ε / (8 * Fintype.card κ * f j))) with hy
  have y0 : 0 < y := by
    have : 0 < 1 - ε := by linarith
    positivity
  have lg := log_one e0 e1
  set t := 2 * ((Fintype.card κ : ℝ) + Real.log (16 / ε)) with ht
  have t0 : 0 < t := by positivity
  set c := 6 / γ * (∑ k, |r k| * ‖G k‖) * ((∑ k, |r k|) * √(2 * t / γ)) with hc
  refine ⟨max 1 ((c / y) ^ 2), y, y0, fun A weak X hX E Φ s true_ => ?_⟩
  have X0 : 0 < X := one_pos.trans_le ((le_max_left _ _).trans hX)
  have small := root_less y0 X0.le ((le_max_right _ _).trans hX)
  have few : ∀ k, √(quanta Φ k) ≤ √(2 * t / γ) * √X := fun k => by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((s.few γ0 low k).trans_eq ?_)
    rw [top, ht]
    ring
  have err : 6 / γ * (∑ k, |r k| * ‖A k‖) * ∑ k, |r k| * √(quanta Φ k) ≤ c * √X := by
    have : ∑ k, |r k| * √(quanta Φ k) ≤ (∑ k, |r k|) * (√(2 * t / γ) * √X) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (few k) (abs_nonneg _)
    have g : ∑ k, |r k| * ‖A k‖ ≤ ∑ k, |r k| * ‖G k‖ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (weak k) (abs_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity)) this (by positivity) (by positivity)).trans_eq ?_
    rw [hc]
    ring
  have main : y * X ≤ ∑ k, r k ^ 2 * (quanta Φ k + 1) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => r k ^ 2 * (quanta Φ k + 1)) (fun k _ => mul_nonneg (sq_nonneg _) (by linarith [quanta_nonneg Φ k])) (Finset.mem_univ j))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (s.plenty e0 e1 j) (sq_nonneg (r j)))
    rw [hy]
    field_simp
  have k := (abs_le.mp (field_mean s.tame s.len true_ γ0 low gaps r)).1
  linarith

/-- The mean square of the number of quanta is at most a fixed number times `X ^ 2`. The number serves for every interaction `A` that is not stronger than `G`. -/
theorem much_all {ε B : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (e0 : 0 < ε) (e1 : ε < 1) (h : W →L[ℂ] W) (G : κ → W →L[ℂ] W) (B0 : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : κ → W →L[ℂ] W, (∀ k, ‖A k‖ ≤ ‖G k‖) → ∀ X, 1 ≤ X → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shines f ε X Φ → (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) → E ≤ top (Fintype.card κ) ε X → -B ≤ E → much 2 Φ ≤ C * X ^ 2 := by
  have lg := log_one e0 e1
  set t := 2 * ((Fintype.card κ : ℝ) + Real.log (16 / ε)) with ht
  have t0 : 0 < t := by positivity
  have h0 := norm_nonneg h
  refine ⟨2 / γ ^ 2 * ((∑ k, ‖G k‖) ^ 2 * (4 * (2 * t / γ + 1)) + (t + B + ‖h‖ + γ) ^ 2), by positivity, fun A weak X X1 E Φ s plain hE lowE => ?_⟩
  have X0 : 0 < X := by linarith
  have tX : top (Fintype.card κ) ε X = t * X := by rw [top, ht]; ring
  have few : ∀ k, quanta Φ k ≤ 2 * t / γ * X := fun k => (s.few γ0 low k).trans_eq (by rw [tX]; ring)
  have a := pow_le_pow_left₀ (len_nonneg _) (acts_len (A := A) s.tame s.len few) 2
  have N0 : 0 ≤ 2 * t / γ * X := by positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at a
  have XX : X ≤ X ^ 2 := by nlinarith
  have q0 : 0 < 2 * t / γ := by positivity
  have b : 2 * t / γ * X + 1 ≤ (2 * t / γ + 1) * X ^ 2 := by nlinarith
  have g := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => norm_nonneg (A k)) (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => weak k) 2
  have a' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2 ^ 2)) (sq_nonneg (∑ k, ‖A k‖))
  have g' := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (2 : ℝ) ^ 2 * ((2 * t / γ + 1) * X ^ 2))
  have c : |E| + ‖h‖ + γ ≤ (t + B + ‖h‖ + γ) * X := by
    rw [tX] at hE
    have : |E| ≤ t * X + B * X := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith
  have c' := pow_le_pow_left₀ (by positivity) c 2
  refine (much_le γ0 low plain s.tame s.len).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_pow] at c'
  linarith

omit [Fintype κ] [DecidableEq κ] [CompleteSpace W] in
/-- The interaction with weaker quanta. -/
theorem weaker {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (ρ : κ → ℝ) (d : W →L[ℂ] W) (k : κ) : ‖((l * ρ k : ℝ) : ℂ) • d‖ ≤ ‖((ρ k : ℝ) : ℂ) • d‖ := by
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, norm_mul, Real.norm_of_nonneg l0.le]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) l1) (norm_nonneg _)

omit [DecidableEq κ] in
/-- The field with weaker couplings is smaller by the same factor. -/
theorem field_weaker (l : ℝ) (ρ : κ → ℝ) (z : κ → ℂ) : field (fun k => l * ρ k) z = l * field ρ z := by
  have : felt (fun k => l * ρ k) z = (l : ℂ) * felt ρ z := by
    rw [felt, felt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [field, field, this, Complex.re_ofReal_mul]
  ring

/-- **A field of a fixed size**, for the couplings `r`, in a state `Φ` of length one with a finite mean of every power of the number of quanta. The strength of single quanta is `l`. For each wave the mean number of quanta and one more, times `l ^ 2`, is at most `N`. The mean square of the field is at least `m`, and the mean of its fourth power is at most `M`, if the light is found with its amplitudes. -/
structure Steady (r : κ → ℝ) (l N m M : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  len : len Φ = 1
  tame : Tame Φ
  few : ∀ k, l ^ 2 * (quanta Φ k + 1) ≤ N
  low : m ≤ ∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ)
  adds : Integrable (fun z => field r z ^ 4 * ‖seen Φ z‖ ^ 2) (area κ)
  high : ∫ z, field r z ^ 4 * ‖seen Φ z‖ ^ 2 ∂(area κ) ≤ M

/-- **Solutions without time with weak quanta and a field of a fixed size.** There are finitely many waves with pairwise different frequencies `f k > 0`. The matter has finitely many levels, the energy `h` and the law `R` that belongs to it. It acts on the wave `k` by `(l ρ k) d`, where `d` is any operator and at least one `ρ k` is not zero. There are positive numbers `N`, `m`, `M` and `l₀`, so that for every strength `l` of single quanta with `0 < l ≤ l₀` there is a solution as in `Steady`. The light has many quanta in all waves at once, as `Shines` says for the energy `1 / l ^ 2`. The energy `E` of the solution lies between two fixed positive multiples of `1 / l ^ 2`. -/
theorem weak_light [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (d : W →L[ℂ] W) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ N m M l₀ : ℝ, 0 < N ∧ 0 < m ∧ 0 < M ∧ 0 < l₀ ∧ l₀ ≤ 1 ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), (1 - ε) * ε / (32 * Fintype.card κ) * (1 / l ^ 2) ≤ E ∧ E ≤ top (Fintype.card κ) ε (1 / l ^ 2) ∧ (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ n) ∧ Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ ∧ Shines f ε (1 / l ^ 2) Φ ∧ Steady (fun k => l * ρ k) l N m M Φ := by
  obtain ⟨γ, γ0, low, gaps⟩ := Litwaves.apart_by (s := Finset.univ) (f := f) (fun k _ => pos k) fun k _ l _ => diff k l
  have low' : ∀ k, γ ≤ f k := fun k => low k (Finset.mem_univ k)
  set G : κ → W →L[ℂ] W := fun k => ((ρ k : ℝ) : ℂ) • d with hG
  obtain ⟨X₁, X₁1, states⟩ := states_all pos cont group hh G e0 e1
  obtain ⟨X₂, y, y0, mean⟩ := mean_all (R := R) γ0 low' (fun k l kl => gaps k (Finset.mem_univ k) l (Finset.mem_univ l) kl) e0 e1 G ρ some
  obtain ⟨C, C0, large⟩ := much_all γ0 low' e0 e1 h G le_rfl
  have r0 : 0 < ∑ k, |ρ k| := by
    obtain ⟨j, hj⟩ := some
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩
  have lg := log_one e0 e1
  set t := 2 * ((Fintype.card κ : ℝ) + Real.log (16 / ε)) with ht
  have t0 : 0 < t := by positivity
  set X₀ := max X₁ X₂ with hX₀
  have X₀1 : 1 ≤ X₀ := X₁1.trans (le_max_left _ _)
  have q1 : 1 ≤ √X₀ := Real.one_le_sqrt.mpr X₀1
  have q0 : 0 < √X₀ := by linarith
  have l1 : 1 / √X₀ ≤ 1 := (div_le_one q0).mpr q1
  refine ⟨2 * t / γ + 1, y, 32 * (∑ k, |ρ k|) ^ 4 * C, 1 / √X₀, by positivity, y0, by positivity, by positivity, l1, fun l l0 small => ?_⟩
  have weak := weaker (l0 := l0) (small.trans l1) ρ d
  have l2 : 0 < l ^ 2 := by positivity
  have unit : l ^ 2 * (1 / l ^ 2) = 1 := mul_one_div_cancel l2.ne'
  have sq1 : l ^ 2 ≤ 1 := pow_le_one₀ l0.le (small.trans l1)
  have big : X₀ ≤ 1 / l ^ 2 := by
    rw [le_div_iff₀ q0] at small
    have := pow_le_pow_left₀ (by positivity) small 2
    rw [mul_pow, Real.sq_sqrt (by linarith), one_pow] at this
    rw [le_div_iff₀ l2]
    linarith
  set X := 1 / l ^ 2 with hX
  obtain ⟨E, Φ, lowE, hE, plain, true_, s⟩ := states _ weak X ((le_max_left _ _).trans big)
  have g0 : 0 < 1 - ε := by linarith
  have X0 : 0 < X := by positivity
  have E0 : 0 ≤ E := le_trans (by positivity) lowE
  have m2 := mean _ weak X ((le_max_right _ _).trans big) E Φ s true_
  have m4 := large _ weak X (X₀1.trans big) E Φ s plain hE (by linarith)
  have four := Forceoften.fourth s.tame fun k => l * ρ k
  refine ⟨E, Φ, lowE, hE, plain, true_, s, ⟨s.one, s.len, s.tame, fun k => ?_, ?_, four.1, four.2.trans ?_⟩⟩
  · have a := mul_le_mul_of_nonneg_left (s.few γ0 low' k) l2.le
    have b : l ^ 2 * (2 * top (Fintype.card κ) ε X / γ) = 2 * t / γ * (l ^ 2 * X) := by rw [top, ht]; ring
    rw [b, unit] at a
    linarith
  · have a : ∀ z, field (fun k => l * ρ k) z ^ 2 * ‖seen Φ z‖ ^ 2 = l ^ 2 * (field ρ z ^ 2 * ‖seen Φ z‖ ^ 2) := fun z => by rw [field_weaker]; ring
    simp only [a]
    rw [integral_const_mul]
    have b := mul_le_mul_of_nonneg_left m2 l2.le
    have c : l ^ 2 * (y * X) = y * (l ^ 2 * X) := by ring
    rw [c, unit] at b
    linarith
  · have a : ∑ k, |l * ρ k| = l * ∑ k, |ρ k| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_pos l0]
    rw [a]
    have b := mul_le_mul_of_nonneg_left m4 (by positivity : 0 ≤ 32 * (l * ∑ k, |ρ k|) ^ 4)
    have c : 32 * (l * ∑ k, |ρ k|) ^ 4 * (C * X ^ 2) = 32 * (∑ k, |ρ k|) ^ 4 * C * (l ^ 2 * X) ^ 2 := by ring
    rw [c, unit] at b
    linarith

/-- **Weak quanta and a field that keeps its size.** This is `weak_light` for matter with any law `R` that is continuous in time and does the same at every time, without the parts about the energy and about the numbers of quanta in single waves. The numbers `N`, `m`, `M` and `l₀` do not depend on the strength `l` of single quanta. -/
theorem weak_states [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (d : W →L[ℂ] W) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) :
    ∃ N m M l₀ : ℝ, 0 < N ∧ 0 < m ∧ 0 < M ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), 0 ≤ E ∧ Timeless f R (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ ∧ Steady (fun k => l * ρ k) l N m M Φ := by
  obtain ⟨h, -, hh⟩ := Boxlaw.matter cont group
  obtain ⟨N, m, M, l₀, N0, m0, M0, l0, -, all⟩ := weak_light pos diff cont group hh d ρ some (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨N, m, M, l₀, N0, m0, M0, l0, fun l lp small => ?_⟩
  obtain ⟨E, Φ, lowE, -, -, true_, -, s⟩ := all l lp small
  exact ⟨E, Φ, le_trans (by norm_num; positivity) lowE, true_, s⟩

#print axioms shift_mono
#print axioms enough_mono
#print axioms states_all
#print axioms mean_all
#print axioms much_all
#print axioms weaker
#print axioms field_weaker
#print axioms weak_light
#print axioms weak_states
end Weaklight
