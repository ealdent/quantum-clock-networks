import Ratebound
import Stirring

/- **The rates of matter in given moving light.** The matter follows Schrödinger's equation with the force of classical waves, in several histories at once. The history `j` has the weight `p j`. This file prepares the main step, which is in `Bodybound`. It takes the rates of the means apart (`part_moves`, `whole_rate`, `alone_rate`) and says that these rates and their changes have bounds in which the number of the waves does not occur (`rates_size`, `rates_change`). -/
namespace Drivenbody
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm)
open Inlight (Evolves drive)
open Standstill Samepitch Pushed Nothingacts Ratebound Stirring

variable {κ : Type*} {J : Type} [Fintype J] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {m : J → ℝ → Q ≃ₗᵢ[ℂ] Q} {h : Q →L[ℂ] Q} {a : κ → Q →L[ℂ] Q} {f : κ → ℝ} {s : Finset κ} {z : J → κ → ℂ} {p : J → ℝ} {q : J → Q} {B : Q →L[ℂ] Q} {A c x y : ℝ}

/-- **Hardly anything happens** in the time from `c - x` to `c + x`: every quantity of the matter with a size of at most one changes by at most `y` between any two times, added up over the histories with their weights. -/
def Quietly (m : J → ℝ → Q ≃ₗᵢ[ℂ] Q) (p : J → ℝ) (q : J → Q) (c x y : ℝ) : Prop := ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∀ t t', c - x ≤ t → t ≤ c + x → c - x ≤ t' → t' ≤ c + x → ∑ j, p j * ‖mean (m j) (q j) B t - mean (m j) (q j) B t'‖ ≤ y

omit [CompleteSpace Q] in
theorem quietly_less (k : Quietly m p q c x y) {x' : ℝ} (le : x' ≤ x) : Quietly m p q c x' y := fun B b1 t t' h1 h2 h3 h4 => k B b1 t t' (by linarith) (by linarith) (by linarith) (by linarith)

omit [CompleteSpace Q] in
/-- Quantities of any size. -/
theorem quietly_all (k : Quietly m p q c x y) (B : Q →L[ℂ] Q) {t t' : ℝ} (h1 : c - x ≤ t) (h2 : t ≤ c + x) (h3 : c - x ≤ t') (h4 : t' ≤ c + x) : ∑ j, p j * ‖mean (m j) (q j) B t - mean (m j) (q j) B t'‖ ≤ ‖B‖ * y := by
  by_cases z0 : ‖B‖ = 0
  · have B0 : B = 0 := norm_eq_zero.mp z0
    rw [z0, zero_mul, B0]
    simp [mean]
  have nC : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z0
  have k1 := k ((‖B‖ : ℂ)⁻¹ • B) (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ z0]) t t' h1 h2 h3 h4
  have k2 := mul_le_mul_of_nonneg_left k1 (norm_nonneg B)
  refine le_trans (le_of_eq ?_) k2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mean_smul, mean_smul, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, norm_norm]
  field_simp

/-- The matter in the history `j` follows Schrödinger's equation with the force of the waves `s`. -/
structure Driven (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (m : J → ℝ → Q ≃ₗᵢ[ℂ] Q) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) (f : κ → ℝ) (s : Finset κ) (z : J → κ → ℂ) (p : J → ℝ) (q : J → Q) (A : ℝ) : Prop where
  alone : ∀ B, Rate P B (Complex.I • acts h B)
  law : ∀ j, Evolves P (m j) (drive a (fun k => -f k) s (z j))
  small : ∀ j k, ‖z j k‖ ≤ 1
  weight : ∀ j, 0 ≤ p j
  weights : ∑ j, p j ≤ 1
  unit : ∀ j, ‖q j‖ = 1
  coupling : ∑ k ∈ s, ‖a k‖ ≤ A

theorem shares_small (d : Driven P m h a f s z p q A) (j : J) (b : Option (κ × Bool)) : ‖shares (z j) b‖ ≤ 1 := by
  rcases b with _ | ⟨k, _ | _⟩
  · exact norm_one.le
  · rw [shares, norm_mul, Complex.norm_I, one_mul]; exact d.small j k
  · rw [shares, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]; exact d.small j k

/-- The size of all rates together. -/
theorem load_small (d : Driven P m h a f s z p q A) (b1 : ‖B‖ ≤ 1) : ∑ b ∈ all s, ‖pushes a B (Complex.I • acts h B) b‖ ≤ 2 * ‖h‖ + 4 * A := by
  refine load_all.trans ?_
  have s1 : ‖Complex.I • acts h B‖ ≤ 2 * ‖h‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (acts_norm h B).trans ?_
    linarith [mul_le_mul_of_nonneg_left b1 (norm_nonneg h)]
  refine add_le_add s1 (le_trans (Finset.sum_le_sum fun k _ => ?_) (le_of_eq_of_le (Finset.mul_sum _ _ _).symm (mul_le_mul_of_nonneg_left d.coupling (by norm_num))))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) b1) (by norm_num)

/-- The mean of `B` in the history `j`, with its weight. -/
noncomputable def part (m : J → ℝ → Q ≃ₗᵢ[ℂ] Q) (p : J → ℝ) (q : J → Q) (B : Q →L[ℂ] Q) (j : J) (t : ℝ) : ℂ := (p j : ℂ) * mean (m j) (q j) B t

theorem part_moves (d : Driven P m h a f s z p q A) (B : Q →L[ℂ] Q) (j : J) (t : ℝ) : HasDerivAt (part m p q B j) (rate (all s) (fun j b => part m p q (pushes a B (Complex.I • acts h B) b) j) (fun j => shares (z j)) (speeds f) j t) t := by
  refine ((light_moves (d.law j) (d.alone B) (q j) t).const_mul (p j : ℂ)).congr_deriv ?_
  rw [rate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [part]; ring

theorem part_change (d : Driven P m h a f s z p q A) (k : Quietly m p q c x y) (B : Q →L[ℂ] Q) {t t' : ℝ} (h1 : c - x ≤ t) (h2 : t ≤ c + x) (h3 : c - x ≤ t') (h4 : t' ≤ c + x) : ∑ j, ‖part m p q B j t - part m p q B j t'‖ ≤ ‖B‖ * y := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (quietly_all k B h1 h2 h3 h4)
  rw [part, part, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.weight j)]

theorem part_size (d : Driven P m h a f s z p q A) (B : Q →L[ℂ] Q) (t : ℝ) : ∑ j, ‖part m p q B j t‖ ≤ ‖B‖ := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans ((Finset.mul_sum Finset.univ p ‖B‖).symm.trans_le (mul_le_of_le_one_right (norm_nonneg B) d.weights))
  rw [part, norm_mul, Complex.norm_real, Real.norm_of_nonneg (d.weight j), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (d.weight j)
  have := mean_le (M := m j) (q j) B t
  rwa [d.unit, one_pow, mul_one] at this

theorem rates_change (d : Driven P m h a f s z p q A) (y0 : 0 ≤ y) (k : Quietly m p q c x y) (b1 : ‖B‖ ≤ 1) (x0 : 0 ≤ x) {t : ℝ} (h1 : c - x ≤ t) (h2 : t ≤ c + x) : ∑ b ∈ all s, ∑ j, ‖part m p q (pushes a B (Complex.I • acts h B) b) j t - part m p q (pushes a B (Complex.I • acts h B) b) j c‖ ≤ (2 * ‖h‖ + 4 * A) * y := by
  refine (Finset.sum_le_sum fun b _ => part_change d k _ h1 h2 (by linarith) (by linarith)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (load_small d b1) y0

theorem rates_size (d : Driven P m h a f s z p q A) (b1 : ‖B‖ ≤ 1) (t : ℝ) : ∑ b ∈ all s, ∑ j, ‖part m p q (pushes a B (Complex.I • acts h B) b) j t‖ ≤ 2 * ‖h‖ + 4 * A :=
  (Finset.sum_le_sum fun _ _ => part_size d _ t).trans (load_small d b1)

theorem speeds_high {H : ℝ} (H0 : 0 ≤ H) (pos : ∀ k ∈ s, 0 ≤ f k) (high : ∀ k ∈ s, f k ≤ H) : ∀ b ∈ all s, |speeds f b| ≤ H := fun b hb => by
  have mem : ∀ {k b}, some (k, b) ∈ all s → k ∈ s := fun ha => (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
  rcases b with _ | ⟨k, _ | _⟩
  · rw [speeds, abs_zero]; exact H0
  · rw [speeds, abs_neg, abs_of_nonneg (pos k (mem hb))]; exact high k (mem hb)
  · rw [speeds, abs_of_nonneg (pos k (mem hb))]; exact high k (mem hb)

theorem speeds_low {lo : ℝ} (low : ∀ k ∈ s, lo ≤ f k) : ∀ b ∈ all s, speeds f b ≠ 0 → lo ≤ |speeds f b| := fun b hb ne => by
  have mem : ∀ {k b}, some (k, b) ∈ all s → k ∈ s := fun ha => (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
  rcases b with _ | ⟨k, _ | _⟩
  · exact absurd rfl ne
  · rw [speeds, abs_neg]; exact (low k (mem hb)).trans (le_abs_self _)
  · rw [speeds]; exact (low k (mem hb)).trans (le_abs_self _)

omit [Fintype J] in
/-- The whole rate of a mean: the energy and the whole force. -/
theorem whole_rate (B : Q →L[ℂ] Q) (j : J) (t : ℝ) : rate (all s) (fun j b => part m p q (pushes a B (Complex.I • acts h B) b) j) (fun j => shares (z j)) (speeds f) j t = part m p q (Complex.I • acts h B) j t + (p j : ℂ) * (Complex.I * mean (m j) (q j) (acts (drive a (fun k => -f k) s (z j) t) B) t) := by
  have e : acts (drive a (fun k => -f k) s (z j) t) B = _ := driven (z j) t
  rw [e, mean_sum, rate, over]
  simp only [shares, speeds, pushes, zero_mul, turn_zero, one_mul, mean_add, mean_smul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [part]; ring

omit [Fintype J] in
/-- The part of the rate that does not turn is the rate of the matter alone. -/
theorem alone_rate {lo : ℝ} (lo0 : 0 < lo) (low : ∀ k ∈ s, lo ≤ f k) (B : Q →L[ℂ] Q) (j : J) (t : ℝ) : ∑ b ∈ (all s).filter (fun b => speeds f b = 0), shares (z j) b * part m p q (pushes a B (Complex.I • acts h B) b) j t = part m p q (Complex.I • acts h B) j t := by
  rw [Finset.sum_filter, over, if_pos (show speeds f none = 0 from rfl), Finset.sum_eq_zero fun k hk => ?_, add_zero, shares, pushes, one_mul]
  have fk := lo0.trans_le (low k hk)
  rw [if_neg (by rw [speeds]; linarith), if_neg (by rw [speeds]; linarith), add_zero]

variable [FiniteDimensional ℂ Q]

/-- The states at the time `c`. -/
theorem steps_at (d : Driven P m h a f s z p q A) (X : J → Q →L[ℂ] Q) {Y : ℝ} (k : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, p j * ‖mean (m j) (q j) (acts (X j) B) c‖ ≤ Y) : ∑ j, p j * ‖pushed (X j) (m j c (q j))‖ ≤ (Module.finrank ℂ Q : ℝ) ^ 2 * Y :=
  all_steps (q := fun j => m j c (q j)) d.weight (fun j => ((m j c).norm_map _).trans (d.unit j)) X k

#print axioms quietly_less
#print axioms quietly_all
#print axioms shares_small
#print axioms load_small
#print axioms part_moves
#print axioms part_change
#print axioms part_size
#print axioms rates_change
#print axioms rates_size
#print axioms speeds_high
#print axioms speeds_low
#print axioms whole_rate
#print axioms alone_rate
#print axioms steps_at
end Drivenbody
