import GowdyArealSwitchRange

/-! # The physical subspace of the switched representation is fixed -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open ArealReadout (position)
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (e : Sign) (F : ArealSum.Family E)

open ArealFree (lift lift_ae)
open ArealFourier (fourier fourier_shift_ae)
open ArealReadout (position_ae)

/- Translating a time amplitude changes the anchor but leaves the switched
packet invariant when the reading is shifted by the same amount. -/
omit [CompleteSpace E] in
theorem view_slide (q r : ℝ) (x : Packet E) :
    view e F r (lift (shift (r-q)) x) = view e F q x := by
  apply Lp.ext
  filter_upwards [matrix e F r (lift (shift (r-q)) x),matrix e F q x,
    lift_ae (shift (r-q)) x] with l hh hk ht
  apply Lp.ext
  rw [ht] at hh
  filter_upwards [hh,hk,(pull e r).quasiMeasurePreserving.ae (shift_ae (r-q) (x l))]
    with b hb hb' hs
  rw [hb,hb',hs,show r-e.val*b-(r-q)=q-e.val*b by ring]

theorem spectral_phase (q r : ℝ) (x : Packet E) :
    ∀ᵐ l : ℝ, ⇑(spectral e F r x l) =ᵐ[volume] fun k =>
      Weyl.phase (-(r-q)*k) • spectral e F q x l k := by
  have he : position (spectral e F r x) =
      lift (shift (r-q)) (position (spectral e F q x)) := by
    simp only [spectral,LinearIsometryEquiv.apply_symm_apply]
    apply (view e F r).injective
    rw [view_slide,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  have ht := lift_ae (shift (r-q)) (position (spectral e F q x))
  rw [← he] at ht
  filter_upwards [ht,position_ae (spectral e F q x),position_ae (spectral e F r x)]
    with l hh hu hv
  rw [hu,hv] at hh
  have hr := congrArg (ArealFourier.fourier (E := E)) hh
  rw [LinearIsometryEquiv.apply_symm_apply] at hr
  rw [hr]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    fourier_shift_ae (r-q) (ArealFourier.fourier.symm (spectral e F q x l))

theorem admissible_move (q r : ℝ) {y : Bool → Packet E} (h : allowed e F q y) :
    allowed e F r y := by
  intro σ
  filter_upwards [h σ,spectral_phase e F q r (y σ)] with l hp he
  filter_upwards [hp,he] with k hk hh
  intro ht
  rw [hh,hk ht,smul_zero]

theorem admissible_fixed (q r : ℝ) (y : Bool → Packet E) :
    allowed e F q y ↔ allowed e F r y :=
  ⟨admissible_move e F q r,admissible_move e F r q⟩

#print axioms view_slide
#print axioms spectral_phase
#print axioms admissible_move
#print axioms admissible_fixed

end ADM.Gowdy.ArealSwitch
