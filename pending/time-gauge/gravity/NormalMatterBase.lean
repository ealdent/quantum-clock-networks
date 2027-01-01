import NormalRates
import NormalExtract

/-! # Recovering the unweighted scalar momentum from one normal and the squared volume test -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

inductive Pilot : L → Prop where
  | vol : Pilot metric.v
  | sq : Pilot squareDensity
  | tr : Pilot metricTrace
  | inv : Pilot metric.w

theorem Pilot.neutral {a : L} (h : Pilot a) (z : Q) : region.velocity z scalar (step a z) = 0 := by
  cases h with
  | vol => rw [confV,conf_scalar]
  | sq => rw [confL,conf_scalar]
  | tr => exact trace_scalar z
  | inv => rw [confW,conf_scalar]

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {K : Op D} {M : L → Op D}

def setup (K : Op D) (M : L → Op D) : Probes D :=
  ⟨K, M metric.v, M squareDensity, M metricTrace, M metric.w⟩

def forceCoeffs (M : L → Op D) (u : Interaction) (f : R) : Probes.Coeff D :=
  ⟨M (spatialForce (metricCoeff metric.v) f), M (matter metric.v u f),
    M (spatialForce (metricCoeff squareDensity) f), M (matter squareDensity u f),
    M (spatialForce (diagCoeff metric.v) f), M (spatialForce (diagCoeff squareDensity) f)⟩

def momentum (K : Op D) (M : L → Op D) (f : R) : Op D :=
  (setup K M).derivative (M (fieldTest f))

theorem Principal.sends {a b d : L} {c : ℝ} (p : Principal K M a b)
    (l : Labels M) (e : Sends a b c d) :
    move (move K (M a)) (M b) = (c:ℂ) • M d := by
  rw [p.rate l _ _ e]
  push_cast
  rw [show 2*((c:ℂ)/2) = c by ring]

/-- Only principal entries involving the scalar mode and the four metric labels. -/
structure Kinematics (K : Op D) (M : L → Op D) : Prop extends Labels M where
  pair : ∀ f h, Principal K M (fieldTest f) (fieldTest h)
  mass : ∀ f h, Principal K M squareDensity (overlap f h)
  mixed : ∀ a, Pilot a → ∀ f, Principal K M a (fieldTest f)

theorem Kinematics.neutral (k : Kinematics K M) {a : L} (h : Pilot a) (f : R) :
    move (move K (M a)) (M (fieldTest f)) = 0 := by
  have e : ∀ z, region.calculus.value z (Γ a (fieldTest f)) = 0 := by
    intro z
    rw [gamma_step,velocity_field,h.neutral,mul_zero,map_zero]
  rw [(k.mixed _ h f).constant k.toLabels _ e,Complex.ofReal_zero,mul_zero,zero_smul]

theorem Kinematics.canonical (k : Kinematics K M) (f h : R) :
    move (momentum K M f) (M (fieldTest h)) = (avg (f*h):ℂ) • (1:Op D) := by
  change move (move ((2/3:ℂ) • move (move K (M squareDensity)) K)
    (M (fieldTest f))) (M (fieldTest h)) = _
  rw [smul_move,smul_move,through (k.neutral .sq f),through (k.neutral .sq h),
    (k.pair f h).rate k.toLabels _ _ (fun z => overlap_symbol z f h),move_smul,
    (k.mass f h).constant k.toLabels _ (fun z => overlap_change z f h)]
  push_cast
  module

theorem wave_kinematics (u : Interaction) (r : ℝ) : Kinematics (H u r 1) mult :=
  ⟨wave_labels,fun _ _ => wave_principal _ _ _ _,fun _ _ => wave_principal _ _ _ _,
    fun _ _ _ => wave_principal _ _ _ _⟩

#print axioms Pilot.neutral
#print axioms Principal.sends
#print axioms Kinematics.neutral
#print axioms Kinematics.canonical
#print axioms wave_kinematics
end ADM.Quantum.NormalField
