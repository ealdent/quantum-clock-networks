import Unaided
import Ourtime
import Cases

/- **Does the reference clock matter?** `Unaided.time` builds the moments from the comparisons with one clock `r`. This page compares the moments that two references give. If the clocks agree with both, the moments are the same up to an explicit error. If comparisons lose much, the strength of the time does depend on the reference, and a case shows it. -/
namespace Whichever
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Anyhow Nochoice Accord Instants OneTime ContinuousLinearMap Unaided Compared

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
variable {a : ι → V →L[ℂ] V} {Φ : V} {ω : ℝ} {K : ℕ} {δ : ℝ}

/-- The moment `θ` as it would be if every hand left the state exactly as it is. No clock and no reference enters it. -/
noncomputable def ideal (ω : ℝ) (Φ : V) (K : ℕ) (θ : ℝ) : World ℝ V := (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (turn θ) ^ l • as fun t : ℝ => turn (ω * t) ^ l • Φ

/-- A state near `Φ`, brought to length one, is still near `Φ`. -/
theorem unit_near (one : ‖Φ‖ = 1) {v : V} (hv : 0 < ‖v‖) : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v - Φ‖ ≤ 2 * ‖v - Φ‖ := by
  have e : ((‖v‖⁻¹ : ℝ) : ℂ) • v - v = ((‖v‖⁻¹ - 1 : ℝ) : ℂ) • v := by push_cast; rw [sub_smul, one_smul]
  have n : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v - v‖ = |1 - ‖v‖| := by
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← abs_norm v, ← abs_mul, abs_norm, sub_mul, inv_mul_cancel₀ hv.ne', one_mul]
  have m : |1 - ‖v‖| ≤ ‖v - Φ‖ := by
    have := abs_norm_sub_norm_le Φ v
    rwa [one, norm_sub_rev] at this
  calc _ = ‖(((‖v‖⁻¹ : ℝ) : ℂ) • v - v) + (v - Φ)‖ := by congr 1; abel
    _ ≤ _ := by linarith [norm_add_le (((‖v‖⁻¹ : ℝ) : ℂ) • v - v) (v - Φ)]

/-- **The moments are near the ideal ones.** Let the average of the `a i` move `Φ` by at most `δ`, with `(K - 1) δ < 1`. Then every moment of the built universe differs from the ideal moment by at most `2 √K (K - 1) δ`. -/
theorem near_ideal (small : ∀ i, ‖a i‖ ≤ 1) (one : ‖Φ‖ = 1) (h : ‖mean a Φ - Φ‖ ≤ δ) (fits : (K - 1) * δ < 1) (θ : ℝ) :
    ‖moment (hand ω a) (all Φ) K θ - ideal ω Φ K θ‖ ≤ 2 * √K * ((K - 1) * δ) := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans h
  have up : ∀ n : ℕ, n < K → (n : ℝ) * δ ≤ (K - 1) * δ := fun n hn => by
    have : (n : ℝ) + 1 ≤ K := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (by linarith) δ0
  have dr := drift (mean_le a small) h
  have alive : ∀ n < K, 0 < ‖(mean a ^ n) Φ‖ := fun n hn => by
    have := norm_sub_norm_le Φ ((mean a ^ n) Φ)
    rw [norm_sub_rev, one] at this
    linarith [dr n, up n hn]
  have each : ∀ l ∈ Finset.range K, ‖rung (mean (hand ω a)) (all Φ) l - as fun t : ℝ => turn (ω * t) ^ l • Φ‖ ≤ 2 * ((K - 1) * δ) := fun l hl => by
    have hl' := Finset.mem_range.mp hl
    have e : rung (mean (hand ω a)) (all Φ) l - (as fun t : ℝ => turn (ω * t) ^ l • Φ) = as fun t : ℝ => turn (ω * t) ^ l • (((‖(mean a ^ l) Φ‖⁻¹ : ℝ) : ℂ) • (mean a ^ l) Φ - Φ) := by
      have f : (fun t : ℝ => turn (ω * t) ^ l • (((‖(mean a ^ l) Φ‖⁻¹ : ℝ) : ℂ) • (mean a ^ l) Φ - Φ)) = fun t : ℝ => ((‖(mean a ^ l) Φ‖⁻¹ : ℝ) : ℂ) • (turn (ω * t) ^ l • (mean a ^ l) Φ) - turn (ω * t) ^ l • Φ := funext fun t => by
        rw [smul_sub, smul_comm]
      rw [rung, mean_hand, steps_norm, steps, f, Ourtime.as_sub ((held_pow ω l _).smul _) (held_pow ω l _)]
      congr 1
      exact (as_smul _ (held_pow ω l _)).symm
    rw [e, as_norm (c := ‖((‖(mean a ^ l) Φ‖⁻¹ : ℝ) : ℂ) • (mean a ^ l) Φ - Φ‖) fun t => by rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]]
    linarith [unit_near one (alive l hl'), dr l, up l hl']
  have k0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e : moment (hand ω a) (all Φ) K θ - ideal ω Φ K θ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (turn θ) ^ l • (rung (mean (hand ω a)) (all Φ) l - as fun t : ℝ => turn (ω * t) ^ l • Φ) := by
    simp only [moment, instant, ideal, smul_sub, Finset.sum_sub_distrib]
  have s : ‖∑ l ∈ Finset.range K, conj (turn θ) ^ l • (rung (mean (hand ω a)) (all Φ) l - as fun t : ℝ => turn (ω * t) ^ l • Φ)‖ ≤ K * (2 * ((K - 1) * δ)) := by
    calc _ ≤ ∑ l ∈ Finset.range K, ‖conj (turn θ) ^ l • (rung (mean (hand ω a)) (all Φ) l - as fun t : ℝ => turn (ω * t) ^ l • Φ)‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.range K, 2 * ((K - 1) * δ) := Finset.sum_le_sum fun l hl => by
          rw [norm_smul, norm_pow, RCLike.norm_conj, turn_norm, one_pow, one_mul]
          exact each l hl
      _ = _ := by simp
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (√K)⁻¹ * _ ≤ (√K)⁻¹ * (K * (2 * ((K - 1) * δ))) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = (√K)⁻¹ * (√K * √K) * (2 * ((K - 1) * δ)) := by rw [Real.mul_self_sqrt k0]; ring
    _ = 2 * √K * ((K - 1) * δ) := by
      rcases Nat.eq_zero_or_pos K with z | z
      · simp [z]
      · have : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast z)).ne'
        field_simp

/-- **Two sets of hands that both leave the state nearly as it is give the same moments**, up to `2 √K (K - 1) (δ + δ')`. -/
theorem either {ι' : Type*} [Fintype ι'] {b : ι' → V →L[ℂ] V} {δ' : ℝ} (small : ∀ i, ‖a i‖ ≤ 1) (small' : ∀ i, ‖b i‖ ≤ 1) (one : ‖Φ‖ = 1)
    (h : ‖mean a Φ - Φ‖ ≤ δ) (h' : ‖mean b Φ - Φ‖ ≤ δ') (fits : (K - 1) * δ < 1) (fits' : (K - 1) * δ' < 1) (θ : ℝ) :
    ‖moment (hand ω a) (all Φ) K θ - moment (hand ω b) (all Φ) K θ‖ ≤ 2 * √K * ((K - 1) * (δ + δ')) := by
  have p := near_ideal (ω := ω) small one h fits θ
  have q := near_ideal (ω := ω) small' one h' fits' θ
  have := norm_sub_le_norm_sub_add_norm_sub (moment (hand ω a) (all Φ) K θ) (ideal ω Φ K θ) (moment (hand ω b) (all Φ) K θ)
  rw [norm_sub_rev (ideal ω Φ K θ)] at this
  linarith

/-- **The reference clock does not matter where the clocks agree.** Let the comparisons be sound, and let every clock agree in `Φ` with the clock `r` with strength `g` and with the clock `s` with strength `g'`, each with its zero points. Then the moments built with `r` and the moments built with `s` differ by at most `2 √K (K - 1) (√(2 (1 - g)) + √(2 (1 - g')))`. -/
theorem references {u : ι → ι → V →L[ℂ] V} (hu : Sound u) (one : ‖Φ‖ = 1) (r s : ι) (φ ψ : ι → ℂ) (hφ : ∀ j, ‖φ j‖ = 1) (hψ : ∀ j, ‖ψ j‖ = 1) {g g' : ℝ}
    (near : ∀ j, g ≤ (φ j * ⟪Φ, u r j Φ⟫_ℂ).re) (near' : ∀ j, g' ≤ (ψ j * ⟪Φ, u s j Φ⟫_ℂ).re) (fits : (K - 1) * √(2 * (1 - g)) < 1) (fits' : (K - 1) * √(2 * (1 - g')) < 1) (θ : ℝ) :
    ‖moment (hand ω fun j => φ j • u r j) (all Φ) K θ - moment (hand ω fun j => ψ j • u s j) (all Φ) K θ‖ ≤ 2 * √K * ((K - 1) * (√(2 * (1 - g)) + √(2 * (1 - g')))) := by
  haveI : Nonempty ι := ⟨r⟩
  have small : ∀ (r : ι) (φ : ι → ℂ), (∀ j, ‖φ j‖ = 1) → ∀ j, ‖φ j • u r j‖ ≤ 1 := fun r φ hφ j => by
    rw [norm_smul, hφ, one_mul]
    exact small_of hu r j
  exact either (small r φ hφ) (small s ψ hψ) one
    (close (a := fun j => φ j • u r j) (small r φ hφ) one fun j => by rw [ContinuousLinearMap.smul_apply, inner_smul_right]; exact near j)
    (close (a := fun j => ψ j • u s j) (small s ψ hψ) one fun j => by rw [ContinuousLinearMap.smul_apply, inner_smul_right]; exact near' j) fits fits' θ

/-- **A case for `Unaided.time` in which loops do not close.** The three hands in a plane of the page `Cases`, with the second clock as the reference, give two moments with a hand of positive length. Their comparisons are sound, and comparing the third clock with the second directly differs from comparing it through the first. -/
theorem occurs {ω : ℝ} (runs : ω ≠ 0) : (∃ s : ℝ, 0 < s ∧ Time ω (fun j => (1 : ℂ) • Cases.lossy 1 j) (1 : ℂ) 2 s) ∧ Cases.lossy 2 1 ≠ Cases.lossy 2 0 * Cases.lossy 0 1 := by
  have q : √(2 * (1 - 3 / 5 : ℝ)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have fits : (((2 : ℕ) : ℝ) - 1) * √(2 * (1 - 3 / 5 : ℝ)) < 1 := by
    push_cast
    linarith
  have T := (time (ω := ω) (K := 2) (Φ := (1 : ℂ)) Cases.loss.1 (by simp) 1 (fun _ => 1) (fun _ => by simp) (g := 3 / 5)
    (fun j => by fin_cases j <;> simp [Cases.lossy, Cases.vec_inner] <;> norm_num) runs (by norm_num) fits).1
  refine ⟨⟨_, ?_, T⟩, Cases.loss.2.1⟩
  push_cast
  nlinarith

/-- **Where comparisons lose much, the reference matters.** For the three hands in a plane the hands made with the first clock as the reference agree less, in pairs, than those made with the second. So the strength of the time that `Unaided.time_stir` gives depends on the reference. -/
theorem differs : accord (fun j => Cases.lossy 0 j) (1 : ℂ) < accord (fun j => Cases.lossy 1 j) (1 : ℂ) := by
  simp [accord, Fin.sum_univ_three, Cases.lossy, Cases.vec_inner]
  norm_num

/-- **A case for `Unaided.time_stir`.** If every comparison is the identity, the hypotheses hold for every number `K` of moments up to the number of clocks. -/
theorem perfect [CompleteSpace V] [DecidableEq ι] [Nonempty ι] (one : ‖Φ‖ = 1) (hK : K ≤ Fintype.card ι) :
    Sound (fun _ _ : ι => (1 : V →L[ℂ] V)) ∧
      (K - 1) * ((Fintype.card ι : ℝ)⁻¹ + Partless.stir fun _ : ι => (1 : V →L[ℂ] V)) + (Fintype.card ι : ℝ)⁻¹ * ∑ _j : ι, √(1 - ‖(1 : V →L[ℂ] V) Φ‖ ^ 2) < agreement (fun _ _ : ι => (1 : V →L[ℂ] V)) Φ := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have k : (K : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  refine ⟨(lossless (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)).mpr fun _ _ _ => one_mul _, ?_⟩
  have s : Partless.stir (fun _ : ι => (1 : V →L[ℂ] V)) = 0 := Partless.stir_separate fun i j _ => by simp
  have ag : agreement (fun _ _ : ι => (1 : V →L[ℂ] V)) Φ = 1 := by
    have : (⟪Φ, Φ⟫_ℂ).re = 1 := by rw [nsq, one]; simp
    simp only [agreement, ContinuousLinearMap.one_apply, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
  rw [s, ag, ContinuousLinearMap.one_apply, one]
  simp only [one_pow, sub_self, Real.sqrt_zero, Finset.sum_const_zero, mul_zero, add_zero]
  rw [← div_eq_mul_inv, div_lt_one p]
  linarith

#print axioms unit_near
#print axioms near_ideal
#print axioms either
#print axioms references
#print axioms occurs
#print axioms differs
#print axioms perfect
end Whichever
