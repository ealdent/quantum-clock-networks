import Hilbert
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/- A list of motions of one state, whose energies differ by multiples of one energy that is nowhere negative. The products of the moved states, weighted as in Hilbert's inequality, can only climb. If the state came back again and again under all these motions at once they would climb above the bound. -/
namespace Climb
open Finset Hilbert
open scoped InnerProductSpace ComplexConjugate

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {D : Submodule ℂ J} {G : D →ₗ[ℂ] J}

/-- An energy that is nowhere negative. -/
structure Positive (G : D →ₗ[ℂ] J) : Prop where
  symm : ∀ d d' : D, ⟪(d : J), G d'⟫_ℂ = ⟪G d, (d' : J)⟫_ℂ
  pos : ∀ d : D, 0 ≤ (⟪(d : J), G d⟫_ℂ).re

/-- A state close to `m` times `x` has nearly the energy of `m` times `x`, or more. -/
theorem low (p : Positive G) {x : D} {ε : ℝ} (small : 4 * (ε * ‖G x‖) ≤ (⟪(x : J), G x⟫_ℂ).re) {m : ℝ} (m0 : 0 ≤ m) {y : D} (h : ‖(y : J) - (m : ℂ) • (x : J)‖ ≤ m * ε) : m ^ 2 * (⟪(x : J), G x⟫_ℂ).re / 2 ≤ (⟪(y : J), G y⟫_ℂ).re := by
  set c := (⟪(x : J), G x⟫_ℂ).re
  have a := p.pos (y - (m : ℂ) • x)
  have e1 : (⟪(x : J), G y⟫_ℂ).re = (⟪(y : J), G x⟫_ℂ).re := by rw [p.symm, ← inner_conj_symm, Complex.conj_re]
  have e2 : (⟪((y - (m : ℂ) • x : D) : J), G (y - (m : ℂ) • x)⟫_ℂ).re = (⟪(y : J), G y⟫_ℂ).re - 2 * m * (⟪(y : J), G x⟫_ℂ).re + m ^ 2 * c := by
    rw [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
    rw [e1]; ring
  have e3 : (⟪(y : J), G x⟫_ℂ).re = m * c + (⟪(y : J) - (m : ℂ) • (x : J), G x⟫_ℂ).re := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul]; ring
  have b : -(m * (ε * ‖G x‖)) ≤ (⟪(y : J) - (m : ℂ) • (x : J), G x⟫_ℂ).re := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ((y : J) - (m : ℂ) • (x : J)) (G x)))).1
    have h2 := mul_le_mul_of_nonneg_right h (norm_nonneg (G x))
    linarith
  rw [e2, e3] at a
  have : m * (m * (ε * ‖G x‖)) ≤ m * (m * (c / 4)) := by gcongr; linarith
  have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * m)
  nlinarith

section list
variable {u : ℝ → ℝ → D} {δ C : ℝ}

/-- The weighted sum of the products of the moved states. -/
noncomputable def total (u : ℝ → ℝ → D) (h : ℝ) (M : ℕ) (t : ℝ) : ℝ := (skew M fun k => (u (k * h) t : J)).re

/-- The rate at which the weighted sum grows. -/
theorem total_deriv {h : ℝ} {M : ℕ} (der : ∀ j < M, ∀ k < M, ∀ t, HasDerivAt (fun t => ⟪(u (j * h) t : J), (u (k * h) t : J)⟫_ℂ) (Complex.I * ((k * h : ℝ) - (j * h : ℝ)) * ⟪(u (j * h) t : J), G (u (k * h) t)⟫_ℂ) t) (t : ℝ) :
    HasDerivAt (total u h M) (h * ((⟪((∑ j ∈ range M, u (j * h) t : D) : J), G (∑ j ∈ range M, u (j * h) t)⟫_ℂ).re - ∑ j ∈ range M, (⟪(u (j * h) t : J), G (u (j * h) t)⟫_ℂ).re)) t := by
  have a : HasDerivAt (fun t => skew M fun k => (u (k * h) t : J)) (∑ j ∈ range M, ∑ k ∈ range M, (if j = k then 0 else (h : ℂ) * ⟪(u (j * h) t : J), G (u (k * h) t)⟫_ℂ)) t := by
    unfold skew
    refine HasDerivAt.fun_sum fun j hj => HasDerivAt.fun_sum fun k hk => ?_
    have := (der j (mem_range.mp hj) k (mem_range.mp hk) t).const_mul (if j = k then (0 : ℂ) else 1 / (((k : ℂ) - j) * Complex.I))
    refine this.congr_deriv ?_
    split_ifs with e
    · rw [zero_mul]
    · have : (k : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm e)
      have := Complex.I_ne_zero
      push_cast
      field_simp
  have b : (∑ j ∈ range M, ∑ k ∈ range M, (if j = k then 0 else (h : ℂ) * ⟪(u (j * h) t : J), G (u (k * h) t)⟫_ℂ)) = (h : ℂ) * (⟪((∑ j ∈ range M, u (j * h) t : D) : J), G (∑ j ∈ range M, u (j * h) t)⟫_ℂ - ∑ j ∈ range M, ⟪(u (j * h) t : J), G (u (j * h) t)⟫_ℂ) := by
    rw [map_sum, Submodule.coe_sum, sum_inner, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [inner_sum, ← add_sum_erase _ _ hj, ← add_sum_erase (range M) (fun k => ⟪(u (j * h) t : J), G (u (k * h) t)⟫_ℂ) hj, if_pos rfl, zero_add, add_sub_cancel_left, mul_sum]
    exact sum_congr rfl fun k hk => if_neg (ne_of_mem_erase hk).symm
  rw [b] at a
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t a
  refine this.congr_deriv ?_
  show ((h : ℂ) * _).re = _
  rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.re_sum]

/-- **What comes back under all the motions at once has none of this energy.** Let the states `u r t`, for the amounts `r` from `0` to `δ`, be moved by energies that differ by `r` times `G`, an energy that is nowhere negative.
    If again and again, for a while, all of them are close to one state `x`, then `x` has no energy `G`. The motions need not have anything else to do with each other. -/
theorem apart (p : Positive G) (δ0 : 0 < δ) {a : ℝ} (size : ∀ r ∈ Set.Icc 0 δ, ∀ t, ‖(u r t : J)‖ ≤ a)
    (der : ∀ r ∈ Set.Icc 0 δ, ∀ r' ∈ Set.Icc 0 δ, ∀ t, HasDerivAt (fun t => ⟪(u r t : J), (u r' t : J)⟫_ℂ) (Complex.I * ((r' : ℂ) - r) * ⟪(u r t : J), G (u r' t)⟫_ℂ) t)
    (bound : ∀ r ∈ Set.Icc 0 δ, ∀ t, (⟪(u r t : J), G (u r t)⟫_ℂ).re ≤ C) {x : D} {ε τ : ℝ} (τ0 : 0 < τ) (small : 4 * (ε * ‖G x‖) ≤ (⟪(x : J), G x⟫_ℂ).re)
    (back : ∀ T : ℝ, ∃ t ≥ T, ∀ s ∈ Set.Icc t (t + τ), ∀ r ∈ Set.Icc 0 δ, ‖(u r s : J) - x‖ ≤ ε) : (⟪(x : J), G x⟫_ℂ).re = 0 := by
  by_contra c0
  have c0 : 0 < (⟪(x : J), G x⟫_ℂ).re := lt_of_le_of_ne (p.pos x) (Ne.symm c0)
  set c := (⟪(x : J), G x⟫_ℂ).re with hc
  have a0 : 0 ≤ a := (norm_nonneg _).trans (size 0 ⟨le_rfl, δ0.le⟩ 0)
  -- The weighted sum of `M + 1` states, corrected so that it can only climb.
  let h : ℕ → ℝ := fun M => δ / (M + 1 : ℕ)
  have h0 : ∀ M, 0 < h M := fun M => by positivity
  have hM : ∀ M : ℕ, h M * (M + 1 : ℕ) = δ := fun M => div_mul_cancel₀ _ (by positivity)
  have amt : ∀ (M j : ℕ), j < M + 1 → (j : ℝ) * h M ∈ Set.Icc 0 δ := fun M j hj => ⟨by have := h0 M; positivity, by
    rw [← hM M, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (h0 M).le⟩
  let W : ℕ → ℝ → ℝ := fun M t => total u (h M) (M + 1) t + δ * C * t
  let g : ℕ → ℝ → ℝ := fun M t => h M * ((⟪((∑ j ∈ range (M + 1), u (j * h M) t : D) : J), G (∑ j ∈ range (M + 1), u (j * h M) t)⟫_ℂ).re - ∑ j ∈ range (M + 1), (⟪(u (j * h M) t : J), G (u (j * h M) t)⟫_ℂ).re) + δ * C
  have dW : ∀ M t, HasDerivAt (W M) (g M t) t := fun M t => by
    have d1 := total_deriv (G := G) (u := u) (h := h M) (M := M + 1) (fun j hj k hk t => by exact_mod_cast der _ (amt M j hj) _ (amt M k hk) t) t
    have d2 : HasDerivAt (fun t : ℝ => δ * C * t) (δ * C) t := by simpa using (hasDerivAt_id t).const_mul (δ * C)
    exact d1.add d2
  have more : ∀ M t, h M * (⟪((∑ j ∈ range (M + 1), u (j * h M) t : D) : J), G (∑ j ∈ range (M + 1), u (j * h M) t)⟫_ℂ).re ≤ g M t := fun M t => by
    have : ∑ j ∈ range (M + 1), (⟪(u (j * h M) t : J), G (u (j * h M) t)⟫_ℂ).re ≤ (M + 1 : ℕ) * C := by
      have := sum_le_card_nsmul (range (M + 1)) (fun j : ℕ => (⟪(u (j * h M) t : J), G (u (j * h M) t)⟫_ℂ).re) C fun j hj => bound _ (amt M j (mem_range.mp hj)) t
      rwa [card_range, nsmul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left this (h0 M).le
    rw [← mul_assoc, hM] at this
    show _ ≤ h M * (_ - _) + δ * C
    rw [mul_sub]; linarith
  have up : ∀ M t, 0 ≤ g M t := fun M t => (mul_nonneg (h0 M).le (p.pos _)).trans (more M t)
  have mono : ∀ M s t, s ≤ t → W M s ≤ W M t := fun M s t st => monotone_of_deriv_nonneg (fun t => (dW M t).differentiableAt) (fun t => by rw [(dW M t).deriv]; exact up M t) st
  -- While all states are close to `x` it climbs fast.
  have fast : ∀ M t, (∀ s ∈ Set.Icc t (t + τ), ∀ r ∈ Set.Icc 0 δ, ‖(u r s : J) - x‖ ≤ ε) → δ * (M + 1 : ℕ) * c / 2 * τ ≤ W M (t + τ) - W M t := fun M t near => by
    have := (convex_Icc t (t + τ)).mul_sub_le_image_sub_of_le_deriv (f := W M) (C := δ * (M + 1 : ℕ) * c / 2) (fun s _ => (dW M s).continuousAt.continuousWithinAt) (fun s _ => (dW M s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(dW M s).deriv]
        refine le_trans ?_ (more M s)
        have m0 : (0 : ℝ) ≤ (M + 1 : ℕ) := by positivity
        have cl : ‖((∑ j ∈ range (M + 1), u (j * h M) s : D) : J) - (((M + 1 : ℕ) : ℝ) : ℂ) • (x : J)‖ ≤ (M + 1 : ℕ) * ε := by
          have e : ((∑ j ∈ range (M + 1), u (j * h M) s : D) : J) - (((M + 1 : ℕ) : ℝ) : ℂ) • (x : J) = ∑ j ∈ range (M + 1), ((u (j * h M) s : J) - x) := by
            rw [sum_sub_distrib, Submodule.coe_sum, sum_const, card_range, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]
          rw [e]
          have := norm_sum_le_of_le (range (M + 1)) (f := fun j : ℕ => (u (j * h M) s : J) - x) (n := fun _ => ε) (fun j hj => near s (interior_subset hs) _ (amt M j (mem_range.mp hj)))
          rwa [sum_const, card_range, nsmul_eq_mul] at this
        have := mul_le_mul_of_nonneg_left (low p small m0 cl) (h0 M).le
        refine le_trans (le_of_eq ?_) this
        rw [← hM M]; ring) t ⟨le_rfl, by linarith⟩ (t + τ) ⟨by linarith, le_rfl⟩ (by linarith)
    rwa [add_sub_cancel_left] at this
  -- So after enough returns it has climbed as high as one likes, and the times for this do not depend on `M`.
  have high : ∀ n : ℕ, ∃ T ≥ 0, ∀ M, n * (δ * (M + 1 : ℕ) * c / 2 * τ) ≤ W M T - W M 0 := fun n => by
    induction n with
    | zero => exact ⟨0, le_rfl, fun M => by simp⟩
    | succ n ih =>
      obtain ⟨T, T0, hT⟩ := ih
      obtain ⟨t, ht, near⟩ := back T
      refine ⟨t + τ, by linarith, fun M => ?_⟩
      have h1 := hT M
      have h2 := fast M t near
      have h3 := mono M T t ht
      rw [Nat.cast_succ, add_mul, one_mul]; linarith
  -- But it is bounded.
  have pi := Real.pi_pos
  have cap : ∀ M t, |total u (h M) (M + 1) t| ≤ Real.pi * ((M + 1 : ℕ) * a ^ 2) := fun M t => by
    refine (inequality (M + 1) _).2.trans (mul_le_mul_of_nonneg_left ?_ pi.le)
    have := sum_le_card_nsmul (range (M + 1)) (fun j : ℕ => ‖(u (j * h M) t : J)‖ ^ 2) (a ^ 2) fun j hj => pow_le_pow_left₀ (norm_nonneg _) (size _ (amt M j (mem_range.mp hj)) t) 2
    rwa [card_range, nsmul_eq_mul] at this
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * Real.pi * a ^ 2 + 1) / (δ * c / 2 * τ))
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨T, -, hT⟩ := high n
  obtain ⟨M, hM'⟩ := exists_nat_gt (δ * C * T)
  have h1 := hT M
  have h2 := abs_le.mp (cap M T)
  have h3 := abs_le.mp (cap M 0)
  have h4 : W M T - W M 0 = total u (h M) (M + 1) T - total u (h M) (M + 1) 0 + δ * C * T := by show _ + _ - (_ + δ * C * 0) = _; ring
  have m1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have h5 := mul_lt_mul_of_pos_left hn m1
  have h6 : ((M + 1 : ℕ) : ℝ) = M + 1 := by push_cast; ring
  rw [h4] at h1
  nlinarith

end list

#print axioms low
#print axioms apart
end Climb
