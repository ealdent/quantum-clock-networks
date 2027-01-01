import TorusOsgoodLimit

/-! # Tested quantum derivatives imply the required integrated balance
The derivative can be that of a different, cylindrical observable. Its
uniform replacement cost is paid twice and is never divided by ℏ. -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

variable {Y G W K : ℝ → ℝ} {δ ε : ℝ}

theorem tested (hG : IntervalIntegrable G volume (-T) T)
    (hK : IntervalIntegrable K volume (-T) T)
    (hd : ∀ t, |t| ≤ T → HasDerivAt W (K t) t)
    (hw : ∀ t, |t| ≤ T → |Y t - W t| ≤ δ)
    (he : ∀ t, |t| ≤ T → |K t - G t| ≤ ε) :
    Balance T (2*δ + ε*T) Y G := by
  refine ⟨hG,?_⟩
  intro t ht
  have ht' := (abs_nonneg _).trans ht
  have hm : uIcc 0 t ⊆ Icc (-T) T := by
    exact Icc_subset_Icc (le_min (neg_nonpos.mpr ht') (abs_le.mp ht).1)
      (max_le ht' (abs_le.mp ht).2)
  have hs : uIcc 0 t ⊆ uIcc (-T) T := by
    rw [uIcc_of_le ((neg_nonpos.mpr ht').trans ht')]
    exact hm
  have hki := hK.mono_set hs
  have hgi := hG.mono_set hs
  have hg : |∫ u in (0:ℝ)..t, K u - G u| ≤ ε*T := by
    have hε : 0 ≤ ε := (abs_nonneg _).trans (he t ht)
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε) ?_).trans ?_
    · intro x hx
      rw [Real.norm_eq_abs]
      exact he x (abs_le.mpr (hm (Ioc_subset_Icc_self hx)))
    simpa only [sub_zero] using mul_le_mul_of_nonneg_left ht hε
  rw [intervalIntegral.integral_sub hki hgi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (abs_le.mpr (hm hx))) hki] at hg
  have a := abs_le.mp (hw 0 (by simpa))
  have b := abs_le.mp (hw t ht)
  rw [abs_le] at hg ⊢
  constructor <;> linarith

theorem derivative_balance (hG : IntervalIntegrable G volume (-T) T)
    (hK : IntervalIntegrable K volume (-T) T)
    (hd : ∀ t, |t| ≤ T → HasDerivAt Y (K t) t)
    (he : ∀ t, |t| ≤ T → |K t - G t| ≤ ε) :
    Balance T (ε*T) Y G := by
  simpa only [mul_zero,zero_add] using
    tested hG hK hd (Y:=Y) (δ:=0) (fun t _ => by simp) he

variable {ι κ : Type*} {L : Filter ι} {l : Filter κ} [NeBot l]

/-- For a fixed cylindrical test cutoff the differentiated balance may
have a test-dependent O(ℏ) term. The other two defects need only tend to
zero after the cutoff is removed. -/
theorem tested_limit {E J : ι → ℝ → ℝ} {W K : κ → ι → ℝ → ℝ}
    {a b c : κ → ℝ} {hbar : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hh : Tendsto hbar L (𝓝 0))
    (he : ∀ n, ∀ᶠ j in L, IntervalIntegrable (J j) volume (-T) T ∧
      IntervalIntegrable (K n j) volume (-T) T ∧
      (∀ t, |t| ≤ T → HasDerivAt (W n j) (K n j t) t) ∧
      (∀ t, |t| ≤ T → |E j t - W n j t| ≤ a n) ∧
      (∀ t, |t| ≤ T → |K n j t - J j t| ≤ b n + c n*hbar j)) :
    VanishingBalance L T E J := by
  have h : Tendsto (fun n => 2*a n + b n*T) l (𝓝 0) := by
    simpa using (ha.const_mul 2).add (hb.mul_const T)
  apply remove_cutoff (b:=c) h hh
  intro n
  filter_upwards [he n] with j hj
  have e := tested hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2
  exact e.weaken (le_of_eq (by ring))

#print axioms tested
#print axioms derivative_balance
#print axioms tested_limit
end ADM.Quantum.Osgood
