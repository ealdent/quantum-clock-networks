import GowdyVolumeChannelLimit
import GowdyVolumeFlow

/-! # Borel volume laws for arbitrary L² input envelopes

The event error estimate is independent of the measured set, which
is allowed to depend on the carrier, time, and all lattice parameters. -/
noncomputable section
namespace ADM.Gowdy.VolumeChannel
open Filter Set VolumeProp
open History VolumeFlow MeasureTheory
open Weyl (phase W)
open ArealFourier (tensor fourier)
open ArealWindow (law event)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


variable {S : Set ℝ}

theorem law_gap (hS : MeasurableSet S) (x y : Kin E) :
    |(law (fourier x) S).toReal - (law (fourier y) S).toReal| ≤
      (‖x‖+‖y‖) * ‖x-y‖ := by
  have he (z : Kin E) : ‖event hS (fourier z)‖ ≤ ‖z‖ :=
    (ArealWindow.event_le _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)
  have hd := abs_norm_sub_norm_le (event hS (fourier x)) (event hS (fourier y))
  rw [← map_sub,← map_sub] at hd
  rw [ArealWindow.law_apply hS,ArealWindow.law_apply hS,
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _),
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (add_le_add (he x) (he y)) (hd.trans (he _)) (abs_nonneg _)
    (by positivity)

theorem target_law (A : Model E) {v : E} (hv : ‖v‖ = 1)
    (s t d : ℝ) (f : Weyl.H) (hS : MeasurableSet S) :
    law (fourier (shift s (target A v s t d f))) S =
      law (Weyl.fourier f) ((fun q => q+(d+3/4*t)) ⁻¹' S) := by
  let a := d+3/4*t
  let y := Weyl.fourier (W 0 a f)
  have hy : ∀ᵐ q : ℝ, ‖y q‖ = ‖Weyl.fourier f (q-a)‖ := by
    unfold y
    rw [Weyl.fourier_W]
    filter_upwards [Weyl.W_ae a (-0) (Weyl.fourier f)] with q hq
    rw [hq,Weyl.action,norm_mul,Weyl.phase_norm,one_mul]
  have ht := ArealWindow.event_translate hS a (x := Weyl.fourier f) (y := y) hy
  have hm : MeasurableSet ((fun q : ℝ => q+a) ⁻¹' S) :=
    hS.preimage (continuous_id.add continuous_const).measurable
  rw [ArealWindow.law_apply hS,ArealWindow.law_apply hm,← ht,
    ArealWindow.event_norm_sq,ArealWindow.event_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ArealFourier.fourier_shift_ae s
    (target A v s t d f)).filter_mono ae_restrict_le,
    (Lp.coeFn_smul (phase (3/4*t*s)) (tensor y (U A s 0 t v))).filter_mono ae_restrict_le,
    (ArealFourier.tensor_ae y (U A s 0 t v)).filter_mono ae_restrict_le]
    with q hq hp he
  rw [hq,target,map_smul,ArealFourier.fourier_tensor,hp,Pi.smul_apply,he,
    norm_smul,Weyl.phase_norm,one_mul,norm_smul,Weyl.phase_norm,one_mul,
    norm_smul,LinearIsometryEquiv.norm_map,hv,mul_one]

theorem law_bound (A : Model E) {v : E} (hv : ‖v‖ = 1)
    (s t d : ℝ) (f : Weyl.H) (hS : MeasurableSet S) :
    |(law (slice A t (shift s (tensor f v))) S).toReal -
      (law (Weyl.fourier f) ((fun q => q+(d+3/4*t)) ⁻¹' S)).toReal| ≤
      (2*‖f‖) * ‖output A v s t f - target A v s t d f‖ := by
  have hh := law_gap hS (evolved A v s t f) (shift s (target A v s t d f))
  have hx : ‖evolved A v s t f‖ = ‖f‖ := by
    rw [evolved,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
      ArealFourier.tensor_norm,hv,mul_one]
  rw [target_law A hv _ _ _ _ hS,hx,LinearIsometryEquiv.norm_map,
    target_norm,hv,mul_one,← two_mul,restore] at hh
  exact hh

section Sequence
variable {D : ℕ → Type} [∀ n, NormedAddCommGroup (D n)]
  [∀ n, InnerProductSpace ℂ (D n)] [∀ n, CompleteSpace (D n)]
variable {A : ∀ n, Model (D n)} {v : ∀ n, D n} {s t d : ℕ → ℝ}

theorem Tracks.uniform_law (ht : Tracks A v s t d) (hv : ∀ n, ‖v n‖ = 1)
    (f : Weyl.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S : Set ℝ, MeasurableSet S →
      |(law (slice (A n) (t n) (shift (s n) (tensor f (v n)))) S).toReal -
        (law (Weyl.fourier f) ((fun q => q+(d n+3/4*t n)) ⁻¹' S)).toReal| < ε := by
  have h := (ht.packet hv f).const_mul (2*‖f‖)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε] with n hn S hS
  exact (law_bound (A n) (hv n) (s n) (t n) (d n) f hS).trans_lt hn

end Sequence

#print axioms law_gap
#print axioms target_law
#print axioms law_bound
#print axioms Tracks.uniform_law

end ADM.Gowdy.VolumeChannel
