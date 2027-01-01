import GowdyVolumeTightBase

/-! # Small momentum mass from position tightness

For a narrow momentum band the Fourier operator followed by restriction
to a fixed interval has small norm. Duality bounds the momentum mass
of an arbitrary packet using this constant and its two position tails. -/

noncomputable section
namespace ADM.Gowdy.VolumeTight
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCurrent VolumeEscape
open VolumeSubtract (run scalar mass)
open ArealFourier (fourier)
open ArealWindow (event event_ae event_inner event_le event_idem)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {R a b l r t d M : ℝ}

omit [CompleteSpace E] in
private theorem partition_three (hlr : l ≤ r) (x : Kin E) :
    left l x + event (measurableSet_Ioc (a := l) (b := r)) x + right r x = x := by
  unfold left right
  apply Lp.ext
  let hl := measurableSet_Iic (a := l)
  let hr := measurableSet_Ioi (a := r)
  let hm := measurableSet_Ioc (a := l) (b := r)
  filter_upwards [Lp.coeFn_add (event hl x + event hm x) (event hr x),
    Lp.coeFn_add (event hl x) (event hm x),event_ae hl x,event_ae hm x,event_ae hr x]
    with q h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄,h₅]
  rcases le_or_gt q l with h|h
  · simp [indicator,not_lt.mpr h,h,not_lt.mpr (h.trans hlr)]
  rcases le_or_gt q r with k|k
  · simp [indicator,h,k,h.not_ge,k.not_gt]
  simp [indicator,k,h.not_ge,k.not_ge]

theorem narrow (hlr : l ≤ r) (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    ‖event (measurableSet_Ioc (a := l) (b := r)) (fourier (cut d x))‖^2 ≤
      (r-l)*(d/Real.pi) := by
  have hc := cut_band d x
  rw [VolumeTrace.probability measurableSet_Ioc hc]
  refine (setIntegral_mono_on (T_integrable_sq hc).integrableOn
    (continuous_const (y := d/Real.pi)).integrableOn_Ioc measurableSet_Ioc ?_).trans_eq ?_
  · intro q _
    have hm := (T_bound d q (cut d x)).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) ((cut_le d x).trans hx))
    exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq (Real.sq_sqrt (by positivity))
  · rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlr),smul_eq_mul]

theorem near_zero_bound (hlr : l ≤ r) (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    ‖cut d x‖^2 ≤ ‖left l (fourier x)‖ + Real.sqrt ((r-l)*(d/Real.pi)) +
      ‖right r (fourier x)‖ := by
  let y := fourier (cut d x)
  let v := fourier x
  let hS := measurableSet_Ioc (a := l) (b := r)
  have hy : ‖y‖ ≤ 1 := (fourier.norm_map _).le.trans ((cut_le d x).trans hx)
  have hv : ‖v‖ ≤ 1 := (fourier.norm_map _).le.trans hx
  have he : ‖cut d x‖^2 = (⟪y,v⟫_ℂ).re := by
    dsimp only [y,v]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),LinearIsometryEquiv.inner_map_map]
    unfold cut
    rw [event_inner,event_idem,event_inner]
    rfl
  have h₁ (u : Kin E) : (⟪y,u⟫_ℂ).re ≤ ‖u‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hy))
  have h₂ : (⟪y,event hS v⟫_ℂ).re ≤ Real.sqrt ((r-l)*(d/Real.pi)) := by
    rw [← event_inner]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
        (Real.le_sqrt_of_sq_le (narrow hlr hd hx))))
  have hs := partition_three hlr v
  rw [he,← hs,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re]
  exact add_le_add (add_le_add (h₁ _) h₂) (h₁ _)

end One

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {t : ι → ℝ} {M d ε : ℝ}

theorem TightPosition.near_zero (hp : TightPosition u X) (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (hε : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in u, ‖cut d (X i)‖ < ε := by
  let h := ε^2/4
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨l,hl⟩ := hp.1 (h^2) (by positivity)
  obtain ⟨s,hs⟩ := hp.2 (h^2) (by positivity)
  let r := max s (l+1)
  have hr : l < r := lt_of_lt_of_le (by linarith) (le_max_right s (l+1))
  have hw : 0 < r-l := sub_pos.mpr hr
  let d := h^2*Real.pi/(r-l)
  have hd : 0 < d := by unfold d; positivity
  have hc : Real.sqrt ((r-l)*(d/Real.pi)) = h := by
    rw [show (r-l)*(d/Real.pi) = h^2 by unfold d; field_simp,Real.sqrt_sq hh.le]
  refine ⟨d,hd,?_⟩
  filter_upwards [hn,hl,hs] with i hi h₁ h₂
  have hleft : ‖left l (fourier (X i))‖ < h := lt_of_pow_lt_pow_left₀ 2 hh.le h₁
  have hmono : ‖right r (fourier (X i))‖ ≤ ‖right s (fourier (X i))‖ :=
    ArealWindow.event_mono _ _ (Ioi_subset_Ioi (le_max_left _ _)) _
  have hright : ‖right r (fourier (X i))‖ < h :=
    lt_of_le_of_lt hmono (lt_of_pow_lt_pow_left₀ 2 hh.le h₂)
  have hm := near_zero_bound hr.le hd hi
  rw [hc] at hm
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  change _ < ε^2
  linarith only [hm,hleft,hright,show 0 < ε^2 by positivity,show h = ε^2/4 from rfl]

#print axioms TightPosition.near_zero
#print axioms narrow
#print axioms near_zero_bound

end ADM.Gowdy.VolumeTight
