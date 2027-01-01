import SplitTranslationChargeMode

/-! The phase selected by exact translation and exclusion of standing waves. -/
noncomputable section
namespace ADM.Split.TranslationCharge
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode sinMode)
open TraceWave (withMomentum)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {n : ℕ} {k : ℤ} {e : E}

variable {a b δ ε : ℝ} {P : Tensor ℝ}

theorem Translation.phase_iff (he : Translation n e) (hk : Nonalias n k) (ha : a ≠ 0)
    (hb : b ≠ 0) (δ ε : ℝ) (P : Tensor ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n e)).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) = 0 ↔
      Real.sin (δ + 8 * k * mesh n - ε) = 0 := by
  have hn : 2 * mesh n ≠ 0 := mul_ne_zero two_ne_zero (mesh_pos n).ne'
  have hfac := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero ha hb)
    ((Dispersion.nonalias_iff n k).mp hk)) hn)
  rw [he.charge hk, mul_eq_zero, or_iff_right hfac]

theorem Translation.aligned (he : Translation n e) (hk : Nonalias n k) (δ a b : ℝ)
    (P : Tensor ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n e)).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k (δ + 8 * k * mesh n)) P) = 0 := by
  rw [he.charge hk, sub_self, Real.sin_zero, mul_zero]

/-- With equal phases the additional resonance condition is exactly divisibility by
the grid side of sixteen times the frequency. -/
theorem Translation.standing_iff (he : Translation n e) (hk : Nonalias n k) (ha : a ≠ 0)
    (hb : b ≠ 0) (δ : ℝ) (P : Tensor ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n e)).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k δ) P) = 0 ↔
      ((n+1 : ℕ) : ℤ) ∣ 16 * k := by
  rw [he.phase_iff hk ha hb, add_sub_cancel_left]
  have h := Dispersion.nonalias_iff n (8 * k)
  rw [Nonalias, Int.cast_mul, Int.cast_ofNat, ← mul_assoc, show (2:ℤ) * 8 = 16 by norm_num] at h
  exact (not_iff_not.mp h).symm

theorem not_resonant (hk : Nonalias n k) (hn : Odd (n+1)) :
    ¬ ((n+1 : ℕ) : ℤ) ∣ 16 * k := by
  intro hd
  apply hk
  have hc : Nat.Coprime (n+1) 8 := hn.coprime_two_right.pow_right 3
  rw [show (16:ℤ) * k = 8 * (2 * k) by ring, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_mul, Int.natAbs_natCast] at hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact hc.dvd_of_dvd_mul_left hd

theorem Translation.standing_ne (he : Translation n e) (hk : Nonalias n k)
    (hn : Odd (n+1)) (ha : a ≠ 0) (hb : b ≠ 0) (δ : ℝ) (P : Tensor ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n e)).eval
      (withMomentum (a • cosMode n k δ) (b • cosMode n k δ) P) ≠ 0 :=
  mt (he.standing_iff hk ha hb δ P).mp (not_resonant hk hn)

variable {y : ℝ → Raw n}

theorem Translation.curve_limit (he : Translation n e) (hk : Nonalias n k)
    (hy : y 0 = diagStep n)
    (hd : HasDerivAt y (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) 0) :
    Tendsto (fun t => (grid n e).eval (y t) / t^2) (𝓝[≠] 0)
      (𝓝 (-(a * b * Real.sin (k * mesh n) / (2 * mesh n)) *
        Real.sin (δ + 8 * k * mesh n - ε))) := by
  rw [← he.charge hk δ ε a b P]
  exact Taub.curve_limit he.flat_zero he.flat_linear hy hd

/-- The phase is fixed modulo π by just one constant shift. -/
theorem Translation.curve_phase (he : Translation n e) (hk : Nonalias n k)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : y 0 = diagStep n)
    (hd : HasDerivAt y (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) 0)
    (h : ∃ᶠ t in 𝓝[≠] 0, (grid n e).eval (y t) = 0) :
    ∃ m : ℤ, ε = δ + 8 * k * mesh n + m * Real.pi := by
  have hz := (he.quadratic _).trans (he.curve_zero hy hd h)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp ((he.phase_iff hk ha hb δ ε P).mp hz)
  refine ⟨-m, ?_⟩
  rw [Int.cast_neg, neg_mul, hm]
  ring

/-- An equal-phase tangent forces every sufficiently close nonzero point of
the curve to violate the translation constraint on an odd-sided grid. -/
theorem Translation.standing_obstruction (he : Translation n e) (hk : Nonalias n k)
    (hn : Odd (n+1)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : y 0 = diagStep n)
    (hd : HasDerivAt y (withMomentum (a • cosMode n k δ) (b • cosMode n k δ) P) 0) :
    ∀ᶠ t in 𝓝[≠] 0, (grid n e).eval (y t) ≠ 0 := by
  by_contra h
  exact he.standing_ne hk hn ha hb δ P
    ((he.quadratic _).trans (he.curve_zero hy hd h))


#print axioms Translation.phase_iff
#print axioms Translation.aligned
#print axioms Translation.standing_iff
#print axioms not_resonant
#print axioms Translation.standing_ne
#print axioms Translation.curve_limit
#print axioms Translation.curve_phase
#print axioms Translation.standing_obstruction

end ADM.Split.TranslationCharge
