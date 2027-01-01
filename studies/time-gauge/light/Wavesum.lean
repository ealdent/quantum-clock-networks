import Lightforce

/- **How strong the light is for complex couplings.** `Lightforce.field_mean` gives the mean square of the field that a body feels. Here the waves have any complex numbers `c k`, and only an upper bound is asked for (`swell_small`). With complex numbers the bound also covers the field at a later time, the change of the field in a time, and the field added up over a time, because each of them is a sum over the waves with other numbers. The bound does not contain the number of the waves. -/
namespace Wavesum
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Portrait (area)
open Askall (amp)
open Asklight (seen seen_sum raise_one raised not_raised amp_more)
open Lightclock (Timeless)
open Pairsums Lightforce

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W}

/-- The amplitudes `z` of the waves, added up with the numbers `c k`. -/
noncomputable def swell (c z : κ → ℂ) : ℂ := ∑ k, c k * z k

/-- One quantum more, shared by the waves with the numbers `c k`. -/
noncomputable def share (c : κ → ℂ) (Φ : (κ →₀ ℕ) → W) : (κ →₀ ℕ) → W := ∑ k, conj (c k) • up k Φ

omit [CompleteSpace W] in
theorem share_tame (tame : Tame Φ) (c : κ → ℂ) : Tame (share c Φ) := tame_sum _ fun k _ => (tame.up k).smul _

variable [DecidableEq κ]

/-- One quantum more is one more factor for the light that is found. -/
theorem seen_share (tame : Tame Φ) (c z : κ → ℂ) : seen (share c Φ) z = conj (swell c z) • seen Φ z := by
  have into : ∀ k, HasSum (fun n => amp n z • up k Φ n) (conj (z k) • seen Φ z) := fun k => by
    refine ((raise_one k).hasSum_iff fun n hn => ?_).mp ?_
    · rw [up_at, not_raised hn]
      simp
    · refine ((seen_sum tame.sq z).const_smul (conj (z k))).congr_fun fun n => ?_
      simp only [Function.comp_apply]
      rw [up_at, raised, add_tsub_cancel_right, smul_smul, smul_smul, ← amp_more, mul_comm]
  have a := hasSum_sum (s := Finset.univ) fun k _ => (into k).const_smul (conj (c k))
  have b : (fun n => ∑ k, conj (c k) • amp n z • up k Φ n) = fun n => amp n z • share c Φ n := funext fun n => by
    rw [share, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [b] at a
  rw [(seen_sum (share_tame tame c).sq z).unique a, swell, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, map_mul]

omit [CompleteSpace W] in
/-- The overlaps for all pairs of waves. -/
theorem share_pairs (tame : Tame Φ) (one : len Φ = 1) (c : κ → ℂ) : ((len (share c Φ) ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, c k * conj (c l) * (pair (down l Φ) (down k Φ) + if k = l then 1 else 0) := by
  have t1 := share_tame tame c
  rw [← pair_self]
  refine (pair_sum' _ t1 fun k => (tame.up k).smul _).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [share, pair_sum _ ((tame.up k).smul _) fun l => (tame.up l).smul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  have t : Tame (if k = l then Φ else 0) := by split_ifs; exacts [tame, tame_zero]
  rw [pair_smul, pair_smul', Complex.conj_conj, pair_move, down_up, pair_add tame ((tame.down k).up l) t, pair_move', pair_if, pair_self, one]
  split_ifs <;> push_cast <;> ring

/-- **An upper bound for the light that is found**, for any numbers `c k`. All frequencies differ from each other by at least `γ > 0`. -/
theorem swell_small (tame : Tame Φ) (one : len Φ = 1) (h : Timeless f R A E Φ) {γ : ℝ} (γ0 : 0 < γ) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) (c : κ → ℂ) :
    Integrable (fun z => ‖swell c z‖ ^ 2 * ‖seen Φ z‖ ^ 2) (area κ) ∧ ∫ z, ‖swell c z‖ ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) ≤ ∑ k, ‖c k‖ ^ 2 * (quanta Φ k + 1) + 2 / γ * (∑ k, ‖c k‖ * ‖A k‖) * ∑ k, ‖c k‖ * √(quanta Φ k) := by
  have t1 := share_tame tame c
  have m1 := Asklight.seen_norm t1.sq
  have e : (fun z => ‖swell c z‖ ^ 2 * ‖seen Φ z‖ ^ 2) = fun z => ‖seen (share c Φ) z‖ ^ 2 := funext fun z => by
    rw [seen_share tame, norm_smul, RCLike.norm_conj, mul_pow]
  rw [e]
  refine ⟨m1.1.integrable_norm_pow two_ne_zero, ?_⟩
  rw [m1.2, ← len_sq]
  have p := congrArg norm (share_pairs tame one c)
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at p
  rw [p]
  have each : ∀ k l, ‖c k * conj (c l) * (pair (down l Φ) (down k Φ) + if k = l then 1 else 0)‖ ≤ (if k = l then ‖c k‖ ^ 2 * (quanta Φ k + 1) else 0) + 1 / γ * (‖c k‖ * ‖A k‖ * (‖c l‖ * √(quanta Φ l)) + ‖c l‖ * ‖A l‖ * (‖c k‖ * √(quanta Φ k))) := fun k l => by
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    split_ifs with e
    · subst e
      have q : pair (down k Φ) (down k Φ) + 1 = ((quanta Φ k + 1 : ℝ) : ℂ) := by
        rw [pair_self, len_down]
        push_cast [quanta]
        rfl
      have q0 := quanta_nonneg Φ k
      rw [q, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have : 0 ≤ 1 / γ * (‖c k‖ * ‖A k‖ * (‖c k‖ * √(quanta Φ k)) + ‖c k‖ * ‖A k‖ * (‖c k‖ * √(quanta Φ k))) := by positivity
      linarith
    · have a := across_small tame one h l k
      have g := mul_le_mul_of_nonneg_right (gaps k l e) (norm_nonneg (pair (down l Φ) (down k Φ)))
      have b : ‖pair (down l Φ) (down k Φ)‖ ≤ 1 / γ * (‖A k‖ * √(quanta Φ l) + ‖A l‖ * √(quanta Φ k)) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ γ0]
        linarith
      rw [add_zero, zero_add]
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
      ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => each k l)).trans_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- **All numbers that are not larger than `b * |r k|`.** The bound is `b ^ 2` times a number that belongs to the couplings `r k`. -/
theorem swell_under (tame : Tame Φ) (one : len Φ = 1) (h : Timeless f R A E Φ) {γ : ℝ} (γ0 : 0 < γ) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) {r : κ → ℝ} {c : κ → ℂ} {b : ℝ} (b0 : 0 ≤ b) (le : ∀ k, ‖c k‖ ≤ b * |r k|) :
    Integrable (fun z => ‖swell c z‖ ^ 2 * ‖seen Φ z‖ ^ 2) (area κ) ∧ ∫ z, ‖swell c z‖ ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) ≤ b ^ 2 * (∑ k, r k ^ 2 * (quanta Φ k + 1) + 2 / γ * (∑ k, |r k| * ‖A k‖) * ∑ k, |r k| * √(quanta Φ k)) := by
  obtain ⟨i, s⟩ := swell_small tame one h γ0 gaps c
  refine ⟨i, s.trans ?_⟩
  have s1 : ∑ k, ‖c k‖ ^ 2 * (quanta Φ k + 1) ≤ b ^ 2 * ∑ k, r k ^ 2 * (quanta Φ k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc, ← sq_abs (r k), ← mul_pow]
    have := quanta_nonneg Φ k
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le k) 2) (by linarith)
  have s2 : ∑ k, ‖c k‖ * ‖A k‖ ≤ b * ∑ k, |r k| * ‖A k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le k) (norm_nonneg _)
  have s3 : ∑ k, ‖c k‖ * √(quanta Φ k) ≤ b * ∑ k, |r k| * √(quanta Φ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le k) (Real.sqrt_nonneg _)
  have s23 := mul_le_mul s2 s3 (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg b0 (Finset.sum_nonneg fun _ _ => by positivity))
  have g := mul_le_mul_of_nonneg_left s23 (by positivity : 0 ≤ 2 / γ)
  linarith

#print axioms share_tame
#print axioms seen_share
#print axioms share_pairs
#print axioms swell_small
#print axioms swell_under
end Wavesum
