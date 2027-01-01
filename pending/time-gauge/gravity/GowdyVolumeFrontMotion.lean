import GowdyVolumePack
import GowdyVolumeTrace
import GowdyVolumeFlowGenerator

/-! # A moving cumulative readout

The state variation is the fixed-threshold current. The threshold
variation contributes its instantaneous speed times the local density.
-/
noncomputable section
namespace ADM.Gowdy.VolumeFront
open History Filter MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumeCurrent VolumePack
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {a b t c s D R : ℝ}

omit [CompleteSpace E] in
private theorem one_comp (x : Kin E) : (1 : E →L[ℂ] E).compLp x = x := by
  apply Lp.ext
  filter_upwards [(1 : E →L[ℂ] E).coeFn_compLp x] with k hk
  exact hk

private theorem readout_rate {u : ℝ → Kin E} {v : Kin E} {q : ℝ → ℝ}
    (hu : HasDerivAt u v t) (hs : ∀ᶠ b in 𝓝 t, Band R (u b)) (hq : HasDerivAt q c t) :
    HasDerivAt (fun b => ‖left (q b) (fourier (u b))‖^2)
      (c * ‖T R (q t) (u t)‖^2 +
        (⟪u t,effect R R 1 (q t) v⟫_ℂ).re +
        (⟪v,effect R R 1 (q t) (u t)⟫_ℂ).re) t := by
  have hd := moving_readout (1 : E →L[ℂ] E) hq hu hu hs hs
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hs₁ (y : Kin E) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hs₂ (y : E) : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hs₃ (w : ℂ) : (c • w).re = c * w.re := by
    rw [← Complex.coe_smul,smul_eq_mul,Complex.re_ofReal_mul]
  simpa only [Function.comp_def,Complex.reCLM_apply,ContinuousLinearMap.one_apply,
    Complex.add_re,hs₃,one_comp,hs₁,hs₂,left] using h

theorem transport {u : ℝ → Kin E} {v : Kin E} {q : ℝ → ℝ} {d : ℝ}
    (hu : HasDerivAt u v t) (hs : ∀ᶠ b in 𝓝 t, Band R (u b)) (hq : HasDerivAt q c t)
    (h : HasDerivAt (fun b => ‖left (q t) (fourier (u b))‖^2) d t) :
    HasDerivAt (fun b => ‖left (q b) (fourier (u b))‖^2)
      (c * ‖T R (q t) (u t)‖^2 + d) t := by
  have hc := h.unique (readout_rate hu hs (hasDerivAt_const t (q t)))
  rw [hc,zero_mul,zero_add,← add_assoc]
  exact readout_rate hu hs hq

theorem moving (A : Model E) {q : ℝ → ℝ} (hq : HasDerivAt q c t)
    (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    HasDerivAt (fun b => below A x b (q b))
      (c * ‖T R (q t) ((history A).U 0 t x)‖^2 -
        VolumeCurrent.flux A R x z 0 t (q t)) t := by
  obtain ⟨w,hw,_⟩ := multiply hR hx
  rw [sub_eq_add_neg]
  exact transport (total_rate A 0 t hz hw)
    (Eventually.of_forall fun b => band_preserved A 0 b hx) hq
    (cumulative_rate A 0 t hz hw hx hb (q t))


#print axioms transport
#print axioms moving
end ADM.Gowdy.VolumeFront
