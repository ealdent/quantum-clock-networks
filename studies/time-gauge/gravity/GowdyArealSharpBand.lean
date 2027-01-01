import GowdyArealEnergy
import GowdyArealWindow
import GowdyArealFourier

/-! # Arbitrarily accurate packets in a finite positive frequency band

Cut off the frequency tail of a compactly supported time pulse, then
translate the remaining band. The translation only changes the time
phase. The width of the band depends on the requested accuracy.
-/
noncomputable section
namespace ADM.Gowdy.ArealSharp
open History MeasureTheory Real Filter Set ArealWindow
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 940000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {δ η : ℝ}

theorem shift_preserves_event {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) (y : Kin E) :
    ‖event hS (ArealFourier.fourier.symm (shift a y))‖ =
      ‖event hS (ArealFourier.fourier.symm y)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [event_norm_sq, event_norm_sq]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ArealFourier.inverse_shift_ae a y] with t ht
  rw [ht, norm_smul, Weyl.phase_norm, one_mul]

private theorem pulse (v : E) (hv : ‖v‖ = 1) (hδ : 0 < δ) :
    ∃ f : Kin E, 0 < ‖f‖ ∧ event (lastEvent δ) (ArealFourier.fourier.symm f) = 0 := by
  have hs : MeasurableSet (Ioo (-δ) δ) := measurableSet_Ioo
  have hf : volume (Ioo (-δ) δ) ≠ ⊤ := by rw [Real.volume_Ioo]; finiteness
  let x := indicatorConstLp 2 hs hf v
  refine ⟨ArealFourier.fourier x, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), hv, one_mul, Real.volume_real_Ioo]
    exact Real.rpow_pos_of_pos (lt_max_of_lt_left (by linarith)) _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  filter_upwards [event_ae (lastEvent δ) x,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := v),
    Lp.coeFn_zero E 2 (volume : Measure ℝ)] with t ht hx hz
  rw [ht, hz, Pi.zero_apply]
  by_cases h : δ ≤ |t|
  · rw [indicator_of_mem (show t ∈ {s : ℝ | δ ≤ |s|} from h), hx,
      indicator_of_notMem (show t ∉ Ioo (-δ) δ from fun h' =>
        (not_lt.mpr h) (abs_lt.mpr h'))]
  rw [indicator_of_notMem (show t ∉ {s : ℝ | δ ≤ |s|} from h)]

omit [CompleteSpace E] in
theorem shifted_support (N a : ℝ) (f : Kin E) (c : ℂ) :
    ∀ᵐ k ∂volume, k ∉ Ioo a (a+2*N) →
      (c • shift (a+N) (f - event (lastEvent N) f)) k = 0 := by
  let z := f - event (lastEvent N) f
  have ht : ∀ᵐ p ∂volume, N ≤ |p| → z p = 0 := by
    filter_upwards [event_ae (lastEvent N) f, Lp.coeFn_sub f (event (lastEvent N) f)]
      with p hp hz
    intro h
    change (f - event (lastEvent N) f) p = 0
    rw [hz, Pi.sub_apply, hp, indicator_of_mem (show p ∈ {s : ℝ | N ≤ |s|} from h), sub_self]
  have hshift : ∀ᵐ k ∂volume, N ≤ |k-(a+N)| → z (k-(a+N)) = 0 :=
    (measurePreserving_sub_right volume (a+N)).quasiMeasurePreserving.ae ht
  filter_upwards [Lp.coeFn_smul c (shift (a+N) z), shift_ae (a+N) z, hshift]
    with k hc hk hz
  intro h
  have hN : N ≤ |k-(a+N)| := by
    by_contra! he
    obtain ⟨hl, hu⟩ := abs_lt.mp he
    exact h ⟨by linarith, by linarith⟩
  change (c • shift (a+N) z) k = 0
  rw [hc, Pi.smul_apply, hk, hz hN, smul_zero]

theorem band (v : E) (hv : ‖v‖ = 1) (hδ : 0 < δ) (hη : 0 < η) (a : ℝ) :
    ∃ K : ℝ, a < K ∧ ∃ y : Kin E, ‖y‖ = 1 ∧
      (∀ᵐ k ∂volume, k ∉ Ioo a K → y k = 0) ∧
      ‖event (lastEvent δ) (ArealFourier.fourier.symm y)‖ < η := by
  obtain ⟨f, hf, ht⟩ := pulse v hv hδ
  have he := lt_min (half_pos hf) (mul_pos (half_pos hf) hη)
  obtain ⟨N, hN, h⟩ := compact_tail (isCompact_singleton (x := f)) he
  obtain ⟨hb, hc⟩ := lt_min_iff.mp (h f (mem_singleton f))
  let z := f - event (lastEvent N) f
  have hz : ‖f‖ / 2 < ‖z‖ :=
    lt_of_lt_of_le (by linarith : ‖f‖ / 2 < ‖f‖ - ‖event (lastEvent N) f‖)
      (norm_sub_norm_le _ _)
  have hp := (half_pos hf).trans hz
  let c := ((‖z‖:ℂ)⁻¹)
  have hn : ‖c‖ = ‖z‖⁻¹ := by
    unfold c
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  refine ⟨a+2*N, by linarith, c • shift (a+N) z, ?_, shifted_support N a f c, ?_⟩
  · rw [norm_smul, hn, LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hp.ne']
  rw [map_smul, map_smul, norm_smul, hn, shift_preserves_event, inv_mul_lt_iff₀ hp]
  have h₀ : ‖event (lastEvent δ) (ArealFourier.fourier.symm z)‖ ≤
      ‖event (lastEvent N) f‖ := by
    unfold z
    rw [map_sub, map_sub, ht, zero_sub, norm_neg]
    exact (event_le _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  exact h₀.trans_lt (hc.trans (mul_lt_mul_of_pos_right hz hη))

#print axioms shift_preserves_event
#print axioms shifted_support
#print axioms band

end ADM.Gowdy.ArealSharp
