import TorusStripeReadLaw

/-! # The probability of a mistaken time reading -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {B : ℝ → Detector} {L : ℝ} {τ η : ℝ → ℝ} {v : ↥AntiWick.Infinite.neutral}

theorem born_integrable (D : Detector) (hv : ‖v‖ = 1) :
    Integrable (fun r : ℝ => r) (born D v) := by
  letI := born_probability D hv
  refine Integrable.of_bound measurable_id.aestronglyMeasurable D.cap ?_
  unfold born
  rw [ae_map_iff (p:=fun x : ℝ => ‖x‖ ≤ D.cap) D.measurable.aemeasurable
    (measurableSet_le measurable_id.norm measurable_const)]
  exact ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (D.bounded z)

def miss (x ε : ℝ) := {y : ℝ | ε ≤ |y - x|}

theorem miss_measurable (x ε : ℝ) : MeasurableSet (miss x ε) :=
  measurableSet_le measurable_const (measurable_id.sub measurable_const).abs

theorem miss_bound (D : Detector) (hv : ‖v‖ = 1) {m ε : ℝ} (hm : 0 < m)
    (hε : 0 < ε) (x : ℝ) :
    (m * ε)^2 * (born (D.scale m⁻¹) v).real (miss x ε) ≤
      (‖D.toProbe.residual v.val‖ + ‖D.act v - ((m*x:ℝ):ℂ) • v‖)^2 := by
  rw [born_mass _ hv (miss_measurable _ _)]
  refine le_trans ?_ (moment_error D hv _)
  apply Law.markov (D.toProbe.centered_admissible (m*x) (show ‖v.val‖ ≤ 1 from hv.le))
    (fun _ => sq_nonneg _) ((D.scale m⁻¹).measurable (miss_measurable _ _))
  intro z hz
  change ε ≤ |m⁻¹ * D.value z - x| at hz
  apply pow_le_pow_left₀ (mul_pos hm hε).le
  have hi := mul_le_mul_of_nonneg_left hz hm.le
  calc
    _ ≤ m * |m⁻¹ * D.value z - x| := hi
    _ = |m * (m⁻¹ * D.value z - x)| := by rw [abs_mul,abs_of_pos hm]
    _ = _ := by rw [mul_sub,mul_inv_cancel_left₀ hm.ne']

/-- The calibrated symbol, fixed independently of the unknown reading x. -/
def calibratedSymbol (β : ScaleTT.Frame) (B : ℝ → Detector) (L : ℝ) (τ : ℝ → ℝ)
    (h : ℝ) : Detector :=
  ((B h).dilate (atPlanck β h).unit).scale (τ h * L)⁻¹

theorem calibrated_act (β : ScaleTT.Frame) (B : ℝ → Detector) (L : ℝ)
    (τ : ℝ → ℝ) (h : ℝ) :
    (calibratedSymbol β B L τ h).act = instrument β B L τ h := by
  rw [calibratedSymbol,Detector.scale_act,Complex.ofReal_inv]
  rfl

def outcome (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ψ : Preparation) (B : ℝ → Detector) (L : ℝ) (τ : ℝ → ℝ) (h x : ℝ) : Measure ℝ :=
  born (calibratedSymbol β B L τ h) (packetState β ρ w ψ h (τ h * x))

theorem outcome_probability (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (hl : Localized α ψ) (B : ℝ → Detector) (L : ℝ) (τ : ℝ → ℝ) {h : ℝ}
    (hh : 0 < h) (x : ℝ) : IsProbabilityMeasure (outcome β ρ w ψ B L τ h x) :=
  born_probability _ (packetState_norm (α:=fun _ => α) hl hh _)

theorem Schedule.miss_bound (q : Schedule β ρ w ψ L B τ η) (hL : 0 < L)
    (hl : Localized α ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| * η h ≤ 1 →
      (outcome β ρ w ψ B L τ h x).real (miss x ε) ≤
        ((2 * η h + η h * |x|)/(L * ε))^2 := by
  filter_upwards [self_mem_nhdsWithin,q.noise,q.result_bound hL] with h hh hn hr x hx
  have ht := q.scale h hh
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) (α:=fun _ => α)
    hl (show 0 < h from hh) (τ h * x)
  have he := Stripe.miss_bound ((B h).dilate (atPlanck β h).unit) hv (mul_pos ht hL) hε x
  have hq := (mul_le_mul_of_nonneg_left (hr x hx) (mul_pos ht hL).le)
  rw [q.scale_error hL hh] at hq
  have e : (τ h * L) * x = τ h * x * L := by ring
  rw [e] at he
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (mul_pos (mul_pos ht hL) hε))).mp
  refine he.trans ((pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_le_add (hn _ hv) hq) 2).trans_eq ?_)
  field_simp
  ring

#print axioms born_integrable
#print axioms miss_bound
#print axioms outcome_probability
#print axioms Schedule.miss_bound

end ADM.Quantum.TorusAtlas.Stripe
