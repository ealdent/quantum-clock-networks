import TorusOsgoodIntegral

/-! # Uniform comparison on both sides of the initial slice -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

set_option maxHeartbeats 630000
variable {r t : ℝ} {Y G : ℝ → ℝ}

def Balance (T r : ℝ) (Y G : ℝ → ℝ) : Prop :=
  IntervalIntegrable G volume (-T) T ∧
  ∀ s, |s| ≤ T → |Y s - Y 0 - ∫ u in (0:ℝ)..s, G u| ≤ r

def Transport (D C T : ℝ) (Y G : ℝ → ℝ) : Prop :=
  ∀ s, |s| ≤ T → 0 ≤ Y s ∧ |G s| ≤ C * phi D (Y s)

theorem reverse_integral (G : ℝ → ℝ) (t : ℝ) :
    (∫ u in (0:ℝ)..t, -G (-u)) = ∫ u in (0:ℝ)..-t, G u := by
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_zero,
    intervalIntegral.integral_symm,neg_neg]

theorem Balance.reverse (h : Balance T r Y G) :
    Balance T r (fun t => Y (-t)) (fun t => -G (-t)) := by
  constructor
  · have e := h.1.symm.comp_mul_left (c:=(-1:ℝ))
    simpa [div_neg_eq_neg_div] using e.neg
  intro s hs
  simp only [neg_zero,reverse_integral]
  exact h.2 _ (by simpa only [abs_neg] using hs : |-s| ≤ T)

theorem Transport.reverse (h : Transport D C T Y G) :
    Transport D C T (fun t => Y (-t)) (fun t => -G (-t)) := by
  intro t ht
  rw [abs_neg]
  exact h _ (by simpa only [abs_neg] using ht : |-t| ≤ T)

theorem cap_le (hD : 0 < D) : D / exp 1 ≤ D :=
  div_le_self hD.le (Real.one_le_exp (by norm_num))

theorem extend_time (hD : 0 < D) (ha : 0 ≤ A) (hc : 0 ≤ C) (ht : t ≤ T)
    (hx : min x (D/exp 1) ≤ bound D C t A) : min x (D/exp 1) ≤ bound D C T A := by
  rcases le_total D A with h | h
  · have e := bound_mono hD C T hD.le h
    rw [bound,div_self hD.ne',Real.one_rpow,mul_one] at e
    exact (min_le_right _ _).trans ((cap_le hD).trans e)
  rcases ha.eq_or_lt with e|e
  · rw [← e,bound_zero] at hx ⊢
    exact hx
  exact hx.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (div_pos e hD) (div_le_one_of_le₀ h hD.le)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht hc)))) hD.le)

theorem upper (hD : 0 < D) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : Balance T r Y G) (hp : Transport D C T Y G)
    (ht : 0 ≤ t) (he : t ≤ T) :
    min (Y t) (D/exp 1) ≤ bound D C T (Y 0 + r) := by
  have ht' := ht.trans he
  have ha := add_nonneg (hp 0 (by simpa)).1 hr
  have w := neg_nonpos.mpr ht'
  have hg : IntervalIntegrable G volume 0 t := by
    apply h.1.mono_set
    rw [uIcc_of_le ht,uIcc_of_le (w.trans ht')]
    exact Icc_subset_Icc w he
  have hs (s : ℝ) (hm : s ∈ Icc 0 t) : |s| ≤ T := by
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans he
  refine extend_time hD ha hc he (forward hD ha hc ht hg
    (fun s hm => (hp s (hs _ hm)).1) ?_ (fun s hm =>
      (le_abs_self _).trans (hp s (hs s hm)).2))
  intro s hm
  linarith only [(abs_le.mp (h.2 s (hs _ hm))).2]

/-- The cap can be removed as soon as the quantitative right hand side is
strictly below D/e, regardless of the energy range. -/
theorem uniform_min (hD : 0 < D) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : Balance T r Y G) (hp : Transport D C T Y G) (ht : |t| ≤ T) :
    min (Y t) (D/exp 1) ≤ bound D C T (Y 0 + r) := by
  rcases le_total 0 t with he|he
  · exact upper hD hc hr h hp he ((le_abs_self _).trans ht)
  simpa only [neg_zero,neg_neg] using
    upper hD hc hr h.reverse hp.reverse (neg_nonneg.mpr he) ((neg_le_abs t).trans ht)

theorem uniform (hD : 0 < D) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : Balance T r Y G) (hp : Transport D C T Y G)
    (hsmall : bound D C T (Y 0 + r) < D/exp 1) (ht : |t| ≤ T) :
    Y t ≤ bound D C T (Y 0 + r) :=
  (min_le_iff.mp (uniform_min hD hc hr h hp ht)).resolve_right (not_le.mpr hsmall)

theorem uniform_cap (hD : 0 < D) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : Balance T r Y G) (hp : Transport D C T Y G)
    (hcap : Y t ≤ D/exp 1) (ht : |t| ≤ T) :
    Y t ≤ bound D C T (Y 0 + r) := by
  simpa only [min_eq_left hcap] using uniform_min hD hc hr h hp ht

#print axioms uniform_min
#print axioms uniform
#print axioms uniform_cap
end ADM.Quantum.Osgood
