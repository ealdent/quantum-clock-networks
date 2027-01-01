import TorusStripeReadInstrument

/-! # Normalized anti-Wick readout laws and physical effects -/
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

/-- The full anti-Wick measurement, followed by one invariant real symbol. -/
def born (D : Detector) (v : ↥AntiWick.Infinite.neutral) : Measure ℝ :=
  ((law AllMode).withDensity
    (fun z => ENNReal.ofReal (‖analyze AllMode v.val z‖ ^ 2))).map D.value

def event (D : Detector) (C : Set ℝ) (hC : MeasurableSet C) : Detector where
  value z := C.indicator (fun _ => (1:ℝ)) (D.value z)
  measurable := (measurable_const.indicator hC).comp D.measurable
  cap := 1
  bounded z := by rw [Set.indicator]; split <;> simp
  invariant j t z := by simp only [D.invariant j t z]

theorem born_total (D : Detector) (v : ↥AntiWick.Infinite.neutral) :
    born D v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (analyze AllMode v.val))).mp (Lp.memLp _)
  rw [born,Measure.map_apply D.measurable MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),resolution_sq]
  rfl

theorem born_probability (D : Detector) (hv : ‖v‖ = 1) : IsProbabilityMeasure (born D v) :=
  ⟨by rw [born_total,hv,one_pow,ENNReal.ofReal_one]⟩

theorem born_mass (D : Detector) (hv : ‖v‖ = 1) {C : Set ℝ} (hC : MeasurableSet C) :
    (born D v).real C = (husimi v.val hv.le).massOf (D.value ⁻¹' C) := by
  let P := husimi v.val (show ‖v.val‖ ≤ 1 from hv.le)
  have hn : 0 ≤ ∫ z in D.value ⁻¹' C, P.weight z ∂P.base :=
    integral_nonneg P.nonneg
  rw [measureReal_def,born,Measure.map_apply D.measurable hC,
    withDensity_apply _ (D.measurable hC),Law.massOf,integral_indicator (D.measurable hC)]
  change (∫⁻ z in D.value ⁻¹' C, ENNReal.ofReal (P.weight z) ∂P.base).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal P.finite.integrableOn (ae_of_all _ P.nonneg),
    ENNReal.toReal_ofReal hn]

theorem event_probability (D : Detector) (hv : ‖v‖ = 1) {C : Set ℝ} (hC : MeasurableSet C) :
    (born D v).real C = Osgood.expect (event D C hC).act v := by
  rw [born_mass D hv hC]
  change _ = (event D C hC).toProbe.expect v.val
  rw [← Probe.mean _ (show ‖v.val‖ ≤ 1 from hv.le),Law.mean,Law.massOf]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : D.value z ∈ C <;> simp [event,Set.indicator,hz]

theorem born_mean (D : Detector) (hv : ‖v‖ = 1) :
    (∫ x, x ∂born D v) = Osgood.expect D.act v := by
  have hm : Measurable (fun z => ENNReal.ofReal (‖analyze AllMode v.val z‖ ^ 2)) :=
    ((Lp.stronglyMeasurable _).measurable.norm.pow_const _).ennreal_ofReal
  rw [born,integral_map (f:=fun x : ℝ => x) D.measurable.aemeasurable measurable_id.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change _ = D.toProbe.expect v.val
  rw [← Probe.mean _ (show ‖v.val‖ ≤ 1 from hv.le),Law.mean]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
  rfl

#print axioms born_probability
#print axioms event_probability
#print axioms born_mean

end ADM.Quantum.TorusAtlas.Stripe
