import Truestates
import Forceoften
import Litwaves

/- **Solutions without time with a strong force on every body.** The solutions of `Truestates` have many quanta in all waves. Here it is shown that every power of the number of quanta has a finite mean in them (`all_tame`), so that `Lightforce` and `Forceoften` can be used. The frequencies must be pairwise different. The result is `strong_field`: for every large energy `X` there is a solution in which the mean square of the field that a body feels is at least a fixed number times `X`, and the field is also found to be strong with a chance that does not go to zero for large `X`. The strengths of single quanta stay fixed. -/
namespace Forcestates
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Waveclocks (energy)
open Portrait (area)
open Geomcount Cutlight Cutstates Pairsums Lightforce
open Asklight (acts seen total)
open Lightclock (Timeless)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {E γ : ℝ} {Φ : (κ →₀ ℕ) → W}

omit [DecidableEq κ] in
theorem total_le (low : ∀ k, γ ≤ f k) (n : κ →₀ ℕ) : γ * total n ≤ energy f n := by
  rw [energy_sum, total, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (low k) (Nat.cast_nonneg _)

omit [DecidableEq κ] in
/-- The equation bounds the number of quanta, for each pattern. -/
theorem pattern (low : ∀ k, γ ≤ f k) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) (n : κ →₀ ℕ) : γ * ((total n + 1 : ℕ) : ℝ) * ‖Φ n‖ ≤ ‖acts A Φ n‖ + (|E| + ‖h‖ + γ) * ‖Φ n‖ := by
  have a := norm_sub_norm_le (((E - energy f n : ℝ) : ℂ) • Φ n) (h (Φ n))
  rw [plain, norm_smul, Complex.norm_real, Real.norm_eq_abs] at a
  have b := h.le_opNorm (Φ n)
  have c : energy f n - |E| ≤ |E - energy f n| := by
    have := neg_abs_le (E - energy f n)
    have := le_abs_self E
    linarith
  have d := mul_le_mul_of_nonneg_right (sub_le_sub_right (total_le low n) |E|) (norm_nonneg (Φ n))
  have e := mul_le_mul_of_nonneg_right c (norm_nonneg (Φ n))
  push_cast
  linarith

omit [DecidableEq κ] in
theorem pattern_sq (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) (n : κ →₀ ℕ) : ((total n + 1 : ℕ) : ℝ) ^ 2 * ‖Φ n‖ ^ 2 ≤ 2 / γ ^ 2 * (‖acts A Φ n‖ ^ 2 + (|E| + ‖h‖ + γ) ^ 2 * ‖Φ n‖ ^ 2) := by
  have a := pow_le_pow_left₀ (by positivity) (pattern low plain n) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖acts A Φ n‖ - (|E| + ‖h‖ + γ) * ‖Φ n‖)]

omit [DecidableEq κ] [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem less {p : ℕ} (hp : Upto (p + 1) Φ) : Upto p Φ :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by push_cast; linarith [(Nat.cast_nonneg (total n) : (0 : ℝ) ≤ total n)]) (Nat.le_succ p)) (sq_nonneg _)) hp

/-- The equation gives one more power. -/
theorem more (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) {p : ℕ} (hp : Upto (p + 1) Φ) : Upto (p + 2) Φ := by
  have s : Summable fun n => 2 / γ ^ 2 * (((total n + 1 : ℕ) : ℝ) ^ p * ‖acts A Φ n‖ ^ 2 + (|E| + ‖h‖ + γ) ^ 2 * (((total n + 1 : ℕ) : ℝ) ^ p * ‖Φ n‖ ^ 2)) :=
    (Summable.add (acts_upto A hp) (Summable.mul_left _ (less hp))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) s
  have a := mul_le_mul_of_nonneg_left (pattern_sq γ0 low plain n) (by positivity : 0 ≤ ((total n + 1 : ℕ) : ℝ) ^ p)
  rw [pow_add]
  linarith

/-- **All powers of the number of quanta have a finite mean** in a solution, if the mean energy of the waves is finite and the matter has a bounded energy. -/
theorem all_tame (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) (sq : Summable fun n => ‖Φ n‖ ^ 2) (mean : Summable fun n => energy f n * ‖Φ n‖ ^ 2) : Tame Φ := by
  have zero : Upto 0 Φ := sq.congr fun n => by rw [pow_zero, one_mul]
  have one : Upto 1 Φ := ((mean.mul_left (1 / γ)).add sq).of_nonneg_of_le (fun _ => by positivity) fun n => by
    have a := mul_le_mul_of_nonneg_right (total_le low n) (sq_nonneg ‖Φ n‖)
    have b : 1 / γ * (γ * total n * ‖Φ n‖ ^ 2) = total n * ‖Φ n‖ ^ 2 := by field_simp
    have c := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1 / γ)
    rw [b] at c
    push_cast
    linarith
  have all : ∀ p, Upto p Φ ∧ Upto (p + 1) Φ := fun p => by
    induction p with
    | zero => exact ⟨zero, one⟩
    | succ p ih => exact ⟨ih.2, more γ0 low plain ih.2⟩
  exact fun p => (all p).1

/-- The length of what the interaction does. -/
theorem acts_len (tame : Tame Φ) (one : len Φ = 1) {N : ℝ} (few : ∀ k, quanta Φ k ≤ N) : len (acts A Φ) ≤ (∑ k, ‖A k‖) * (2 * √(N + 1)) := by
  rw [acts_parts]
  refine (len_sum _ fun k => ((tame.on _).up k).add ((tame.on _).down k)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (len_add ((tame.on _).up k) ((tame.on _).down k)).trans ?_
  rw [up_on, down_on]
  have a := len_on (tame.up k) (A k)
  have b := len_on (tame.down k) (adjoint (A k))
  rw [LinearIsometryEquiv.norm_map] at b
  have c : len (up k Φ) ≤ √(N + 1) := Real.le_sqrt_of_sq_le (by
    rw [len_up k tame, len_down, one, one_pow]
    exact add_le_add_right (few k) 1)
  have d : len (down k Φ) ≤ √(N + 1) := by
    rw [len_quanta]
    exact Real.sqrt_le_sqrt ((few k).trans (by linarith))
  have c' := mul_le_mul_of_nonneg_left c (norm_nonneg (A k))
  have d' := mul_le_mul_of_nonneg_left d (norm_nonneg (A k))
  linarith

/-- **A bound for the mean square of the number of quanta** in a solution. -/
theorem much_le (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) (tame : Tame Φ) (one : len Φ = 1) : much 2 Φ ≤ 2 / γ ^ 2 * (len (acts A Φ) ^ 2 + (|E| + ‖h‖ + γ) ^ 2) := by
  have s1 := (acts_tame A tame).sq
  have s2 := tame.sq.mul_left ((|E| + ‖h‖ + γ) ^ 2)
  have k := (tame 2).tsum_le_tsum (pattern_sq γ0 low plain) ((s1.add s2).mul_left _)
  rw [tsum_mul_left, s1.tsum_add s2, tsum_mul_left, ← len_sq, ← len_sq, one, one_pow, mul_one] at k
  exact k

/-- **A state with many quanta in all waves**, for the energy `X`. There are `d` waves. With a chance of at least `1 - ε` every wave has at least `⌊ε X / (8 d f k)⌋` and at most `⌊X log (8 d / ε) / f k⌋` quanta, all at once. The mean energy of the waves is at most `4 X (d + log (16 / ε))`. Every power of the number of quanta has a finite mean. -/
structure Shines (f : κ → ℝ) (ε X : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  many : 1 - ε ≤ ∑ n ∈ range (least f X (8 / ε)) (most f X (8 / ε)), ‖Φ n‖ ^ 2
  mean : ∃ T, T ≤ 2 * top (Fintype.card κ) ε X ∧ HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T
  tame : Tame Φ

/-- **A strong field for the couplings `r`**, if the light is found with its amplitudes. The mean square of the field is at least `y X`. With a chance of at least `p` the square of the field is at least `y X / 2`. -/
structure Felt (r : κ → ℝ) (y p X : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop where
  mean : y * X ≤ ∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ)
  often : p ≤ ∫ z in {z | y * X / 2 ≤ field r z ^ 2}, ‖seen Φ z‖ ^ 2 ∂(area κ)

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem Shines.len {ε X : ℝ} (s : Shines f ε X Φ) : len Φ = 1 := by rw [Pairsums.len, s.one.tsum_eq, Real.sqrt_one]

omit [DecidableEq κ] [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem quanta_adds (tame : Tame Φ) (k : κ) : Summable fun n : κ →₀ ℕ => (n k : ℝ) * ‖Φ n‖ ^ 2 := (show Upto 1 Φ from tame 1).of_nonneg_of_le (fun _ => by positivity) fun n => by
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Asklight.le_total n k).trans (Nat.le_succ _)) (sq_nonneg _)

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
/-- The mean number of quanta in a wave is not larger than this. -/
theorem Shines.few {ε X : ℝ} (s : Shines f ε X Φ) (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (k : κ) : quanta Φ k ≤ 2 * top (Fintype.card κ) ε X / γ := by
  obtain ⟨T, hT, mean⟩ := s.mean
  rw [le_div_iff₀ γ0]
  refine le_trans ?_ hT
  rw [quanta, ← tsum_mul_right]
  refine hasSum_le (fun n => ?_) ((quanta_adds s.tame k).mul_right γ).hasSum mean
  have a := Truecounts.energy_ge (f := f) (fun k => γ0.le.trans (low k)) n k
  have b := mul_le_mul_of_nonneg_left (low k) (Nat.cast_nonneg (α := ℝ) (n k))
  have c := mul_le_mul_of_nonneg_right (b.trans a) (sq_nonneg ‖Φ n‖)
  linarith

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
/-- The mean number of quanta in a wave is not smaller than this. -/
theorem Shines.plenty {ε X : ℝ} (s : Shines f ε X Φ) (e0 : 0 < ε) (e1 : ε < 1) (k : κ) : (1 - ε) * (X / (8 / ε * Fintype.card κ * f k)) ≤ quanta Φ k + 1 := by
  have a : (least f X (8 / ε) k : ℝ) * ∑ n ∈ range (least f X (8 / ε)) (most f X (8 / ε)), ‖Φ n‖ ^ 2 ≤ quanta Φ k := by
    refine le_trans ?_ ((quanta_adds s.tame k).sum_le_tsum (range (least f X (8 / ε)) (most f X (8 / ε))) fun _ _ => by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast (range_mem.mp hn k).1) (sq_nonneg _)
  have b := mul_le_mul_of_nonneg_left s.many (Nat.cast_nonneg (α := ℝ) (least f X (8 / ε) k))
  have c := (Nat.lt_floor_add_one (X / (8 / ε * Fintype.card κ * f k))).le
  change _ ≤ (least f X (8 / ε) k : ℝ) + 1 at c
  have d := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1 - ε)
  linarith

theorem root_less {c y X : ℝ} (y0 : 0 < y) (X0 : 0 ≤ X) (h : (c / y) ^ 2 ≤ X) : c * √X ≤ y * X := by
  have a : c / y ≤ √X := Real.le_sqrt_of_sq_le h
  rw [div_le_iff₀ y0] at a
  have b := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg X)
  have e := Real.mul_self_sqrt X0
  calc c * √X ≤ √X * y * √X := b
    _ = y * (√X * √X) := by ring
    _ = _ := by rw [e]

/-- The mean square of the field grows at least in step with the energy `X`. -/
theorem mean_large {ε : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) (e0 : 0 < ε) (e1 : ε < 1) (A : κ → W →L[ℂ] W) (r : κ → ℝ) (some : ∃ k, r k ≠ 0) :
    ∃ X₀ y : ℝ, 0 < y ∧ ∀ X, X₀ ≤ X → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shines f ε X Φ → Timeless f R A E Φ → y * X ≤ ∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) := by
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
  set c := 6 / γ * (∑ k, |r k| * ‖A k‖) * ((∑ k, |r k|) * √(2 * t / γ)) with hc
  refine ⟨max 1 ((c / y) ^ 2), y, y0, fun X hX E Φ s true_ => ?_⟩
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
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [hc]
    ring
  have main : y * X ≤ ∑ k, r k ^ 2 * (quanta Φ k + 1) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => r k ^ 2 * (quanta Φ k + 1)) (fun k _ => mul_nonneg (sq_nonneg _) (by linarith [quanta_nonneg Φ k])) (Finset.mem_univ j))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (s.plenty e0 e1 j) (sq_nonneg (r j)))
    rw [hy]
    field_simp
  have k := (abs_le.mp (field_mean s.tame s.len true_ γ0 low gaps r)).1
  linarith

/-- The mean square of the number of quanta is at most a fixed number times `X ^ 2`. -/
theorem much_large {ε B : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (e0 : 0 < ε) (e1 : ε < 1) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (B0 : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X, 1 ≤ X → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shines f ε X Φ → (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) → E ≤ top (Fintype.card κ) ε X → -B ≤ E → much 2 Φ ≤ C * X ^ 2 := by
  have lg := log_one e0 e1
  set t := 2 * ((Fintype.card κ : ℝ) + Real.log (16 / ε)) with ht
  have t0 : 0 < t := by positivity
  have h0 := norm_nonneg h
  refine ⟨2 / γ ^ 2 * ((∑ k, ‖A k‖) ^ 2 * (4 * (2 * t / γ + 1)) + (t + B + ‖h‖ + γ) ^ 2), by positivity, fun X X1 E Φ s plain hE lowE => ?_⟩
  have X0 : 0 < X := by linarith
  have tX : top (Fintype.card κ) ε X = t * X := by rw [top, ht]; ring
  have few : ∀ k, quanta Φ k ≤ 2 * t / γ * X := fun k => (s.few γ0 low k).trans_eq (by rw [tX]; ring)
  have a := pow_le_pow_left₀ (len_nonneg _) (acts_len (A := A) s.tame s.len few) 2
  have N0 : 0 ≤ 2 * t / γ * X := by positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at a
  have XX : X ≤ X ^ 2 := by nlinarith
  have q0 : 0 < 2 * t / γ := by positivity
  have b : 2 * t / γ * X + 1 ≤ (2 * t / γ + 1) * X ^ 2 := by nlinarith
  have a' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2 ^ 2)) (sq_nonneg (∑ k, ‖A k‖))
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

/-- **Every state with many quanta that solves the equation has a strong field.** The numbers `X₀`, `y` and `p` do not depend on `X`, on the energy `E` or on the state. -/
theorem one_field {ε B : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) (e0 : 0 < ε) (e1 : ε < 1) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (B0 : 0 ≤ B) (r : κ → ℝ) (some : ∃ k, r k ≠ 0) :
    ∃ X₀ y p : ℝ, 0 < y ∧ 0 < p ∧ ∀ X, X₀ ≤ X → ∀ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Shines f ε X Φ → Timeless f R A E Φ → (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) → E ≤ top (Fintype.card κ) ε X → -B ≤ E → Felt r y p X Φ := by
  obtain ⟨X₁, y, y0, mean⟩ := mean_large (R := R) γ0 low gaps e0 e1 A r some
  obtain ⟨C, C0, large⟩ := much_large γ0 low e0 e1 h A B0
  have r0 : 0 < ∑ k, |r k| := by
    obtain ⟨j, hj⟩ := some
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩
  refine ⟨max 1 X₁, y, y ^ 2 / (128 * (∑ k, |r k|) ^ 4 * C), y0, by positivity, fun X hX E Φ s true_ plain hE lowE => ?_⟩
  have X1 : 1 ≤ X := (le_max_left _ _).trans hX
  have X0 : 0 < X := by linarith
  have m := mean X ((le_max_right _ _).trans hX) E Φ s true_
  refine ⟨m, ?_⟩
  have yX : 0 < y * X := mul_pos y0 X0
  have q : √(y * X / 2) ^ 2 = y * X / 2 := Real.sq_sqrt (by positivity)
  have k := Forceoften.often s.tame s.len r (y := √(y * X / 2)) (by rw [q]; linarith)
  have e : {z : κ → ℂ | √(y * X / 2) ≤ |field r z|} = {z | y * X / 2 ≤ field r z ^ 2} := Set.ext fun z => by
    simp only [Set.mem_setOf_eq, Real.sqrt_le_iff, abs_nonneg, sq_abs, true_and]
  rw [q, e] at k
  set P := ∫ z in {z | y * X / 2 ≤ field r z ^ 2}, ‖seen Φ z‖ ^ 2 ∂(area κ) with hP
  have P0 : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have a : (y * X / 2) ^ 2 ≤ (∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) - y * X / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (large X X1 E Φ s plain hE lowE) (by positivity : 0 ≤ 32 * (∑ k, |r k|) ^ 4)) P0
  rw [div_le_iff₀ (by positivity)]
  have c := a.trans (k.trans b)
  have X2 : 0 < X ^ 2 := by positivity
  refine le_of_mul_le_mul_right (a := X ^ 2) ?_ X2
  linarith

/-- **Solutions without time for every large energy.** There are finitely many waves with frequencies `f k > 0`, and some of the frequencies may be equal. The matter has finitely many levels and any law `R` of its own that is continuous in time and does the same at every time. It acts on the wave `k` by any fixed operator `A k`. For every energy `X` that is large enough there is a solution as in `Shines`. The energy `E` of the solution lies between two fixed positive multiples of `X`. -/
theorem bright_states [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (A : κ → W →L[ℂ] W) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X, X₀ ≤ X → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), (1 - ε) * ε / (32 * Fintype.card κ) * X ≤ E ∧ E ≤ top (Fintype.card κ) ε X ∧ (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) ∧ Timeless f R A E Φ ∧ Shines f ε X Φ := by
  obtain ⟨j, low⟩ := Finite.exists_min f
  set B := shift f A ‖h‖ ε + ‖h‖ with hB
  have B0 : 0 ≤ B := add_nonneg (shift_nonneg pos A (norm_nonneg h) e0) (norm_nonneg h)
  have d0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have fj := pos j
  have g0 : 0 < 1 - ε := by linarith
  set u := (1 - ε) * ε / (32 * Fintype.card κ) with hu
  have u0 : 0 < u := by positivity
  refine ⟨max (max 1 (enough f A ‖h‖ ε)) ((f j + 2 * B) / (2 * u)), one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _)), fun X hX => ?_⟩
  have X0 : 0 < X := one_pos.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  obtain ⟨E, Φ, one, plain, true_, many, hE, T, hT, rel, mean⟩ := Truestates.true_states pos cont group hh A e0 e1 X0 ((le_max_right _ _).trans ((le_max_left _ _).trans hX))
  have s : Shines f ε X Φ := ⟨one, many, ⟨T, hT, mean⟩, all_tame fj low plain one.summable mean.summable⟩
  refine ⟨E, Φ, ?_, hE, plain, true_, s⟩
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

/-- **Solutions without time in which the light is strong for every body.** There are finitely many waves with pairwise different frequencies `f k > 0`. The matter has finitely many levels and any law `R` of its own that is continuous in time and does the same at every time. It acts on the wave `k` by any fixed operator `A k`. There are finitely many bodies `b`. The body `b` feels the field with the couplings `r b k`, and at least one of them is not zero. For every `ε` between zero and one there are numbers `X₀`, `y b > 0` and `p b > 0`, so that for every energy `X ≥ X₀` there is a solution of the equation without time as in `Shines` and `Felt`. Its energy `E` is at least a fixed positive multiple of `X`. -/
theorem strong_field [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (A : κ → W →L[ℂ] W) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) {β : Type*} [Fintype β] (r : β → κ → ℝ) (some : ∀ b, ∃ k, r b k ≠ 0) :
    ∃ (X₀ : ℝ) (y p : β → ℝ), 0 < X₀ ∧ (∀ b, 0 < y b ∧ 0 < p b) ∧ ∀ X, X₀ ≤ X → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), (1 - ε) * ε / (32 * Fintype.card κ) * X ≤ E ∧ E ≤ top (Fintype.card κ) ε X ∧ Timeless f R A E Φ ∧ Shines f ε X Φ ∧ ∀ b, Felt (r b) (y b) (p b) X Φ := by
  obtain ⟨h, -, hh⟩ := Boxlaw.matter cont group
  obtain ⟨γ, γ0, low, gaps⟩ := Litwaves.apart_by (s := Finset.univ) (f := f) (fun k _ => pos k) fun k _ l _ => diff k l
  obtain ⟨X₂, X₂0, states⟩ := bright_states pos cont group hh A e0 e1
  choose X₁ y p y0 p0 all using fun b => one_field (R := R) γ0 (fun k => low k (Finset.mem_univ k)) (fun k l kl => gaps k (Finset.mem_univ k) l (Finset.mem_univ l) kl) e0 e1 h A le_rfl (r b) (some b)
  refine ⟨max X₂ (∑ b, |X₁ b|), y, p, X₂0.trans_le (le_max_left _ _), fun b => ⟨y0 b, p0 b⟩, fun X hX => ?_⟩
  have X0 : 0 < X := X₂0.trans_le ((le_max_left _ _).trans hX)
  obtain ⟨E, Φ, lowE, hE, plain, true_, s⟩ := states X ((le_max_left _ _).trans hX)
  have E0 : 0 ≤ E := le_trans (by have : 0 < 1 - ε := by linarith
                                  positivity) lowE
  refine ⟨E, Φ, lowE, hE, true_, s, fun b => all b X ?_ E Φ s true_ plain hE (by linarith)⟩
  have := Finset.single_le_sum (f := fun b => |X₁ b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  exact (le_abs_self _).trans (this.trans ((le_max_right _ _).trans hX))

/-- **The force on a body.** The body `d` has two values, `d * d = 1`, and it is coupled to the wave `k` with the strength `r k`. If the light is found with the amplitudes `z`, the operator of the force is `push (fun k => r k • d) z`. Its mean square is at least `y X`. With a chance of at least `p` its square is at least `y X / 2` in the state that the matter then has. -/
theorem Felt.force {r : κ → ℝ} {y p X : ℝ} (o : Felt r y p X Φ) (adds : Summable fun n => ‖Φ n‖ ^ 2) {d : W →L[ℂ] W} (sym : adjoint d = d) (sq : d * d = 1) :
    y * X ≤ ∫ z, ‖Asklight.push (fun k => (r k : ℂ) • d) z (seen Φ z)‖ ^ 2 ∂(area κ) ∧ p ≤ ∫ z in {z | y * X / 2 * ‖seen Φ z‖ ^ 2 ≤ ‖Asklight.push (fun k => (r k : ℂ) • d) z (seen Φ z)‖ ^ 2}, ‖seen Φ z‖ ^ 2 ∂(area κ) := by
  simp only [push_body sym sq]
  refine ⟨o.mean, o.often.trans ?_⟩
  refine setIntegral_mono_set (Asklight.seen_norm adds).1.norm.integrable_sq.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun z hz => ?_)
  exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)

#print axioms total_le
#print axioms pattern
#print axioms pattern_sq
#print axioms less
#print axioms more
#print axioms all_tame
#print axioms acts_len
#print axioms much_le
#print axioms Shines.len
#print axioms quanta_adds
#print axioms Shines.few
#print axioms Shines.plenty
#print axioms root_less
#print axioms mean_large
#print axioms much_large
#print axioms one_field
#print axioms bright_states
#print axioms strong_field
#print axioms Felt.force
end Forcestates
