import ConeEnergy
import VolumeSymbol

/-! # Data for the volume and tensor approximation

The envelope equation is independent of the action multiplier M.
The initial error in normal derivative and the forcing are controlled
by two integrable spatial majorants, also independent of M. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG Set MeasureTheory
set_option maxHeartbeats 850000

structure Envelope (c k T : ℝ) (f : Field) : Prop where
  smooth : ContDiffOn ℝ 2 f positive
  eqn : ∀ t ∈ Icc 1 T, ∀ x : ℝ,
    2 * Complex.I * (c:ℂ) * dt f (t,x) -
      ((8 / (3*t^2) : ℝ) : ℂ) * dx (dx f) (t,x) +
      ((2*k^2/3 * inverseArea t * x^2 : ℝ) : ℂ) * f (t,x) = 0

structure Bounds (T : ℝ) (f : Field) (J K : ℝ → ℝ) : Prop where
  integrableJ : Integrable J
  integrableK : Integrable K
  initial : ∀ x, ‖dt f (1,x)‖^2 ≤ J x
  forcing : ∀ t ∈ Icc 1 T, ∀ x, ‖dt (dt f) (t,x)‖^2 ≤ K x

def phase (M c t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((M*c:ℝ):ℂ) * ((t:ℂ)-1))

def approx (M c : ℝ) (f : Field) (p : ℝ × ℝ) := phase M c p.1 * f p

def start (f : Field) (x : ℝ) := f (1,x)

def exactWave (M c k : ℝ) (f : Field) :=
  history (speed M) (M*c) (coupling M k) (start f)

def error (M c k : ℝ) (f : Field) (V x : ℝ) :=
  exactWave M c k f (V,x) - approx M c f (V,x)

def budget (T : ℝ) (J K : ℝ → ℝ) :=
  Real.exp 1 * ((∫ x, J x) + T*(T-1)*(∫ x, K x))

variable {c k T M : ℝ} {f : Field}

theorem Envelope.start_c2 (h : Envelope c k T f) : ContDiff ℝ 2 (start f) :=
  h.smooth.comp_contDiff (f := fun x : ℝ => ((1:ℝ),x)) (by fun_prop) (fun _ => (zero_lt_one : (0:ℝ) < 1))

theorem Envelope.physical (h : Envelope c k T f) (hm : 0 < M) :
    Physical (speed M) (M*c) (coupling M k) (exactWave M c k f) :=
  history_physical (speed_pos hm).ne' _ _ h.start_c2

theorem Envelope.starts (h : Envelope c k T f) (hm : 0 < M) :
    Starts (M*c) (start f) (exactWave M c k f) :=
  history_starts (speed_pos hm).ne' _ _ h.start_c2

theorem phase_one (M c : ℝ) : phase M c 1 = 1 := by simp [phase]

theorem phase_norm (M c t : ℝ) : ‖phase M c t‖ = 1 := by
  simp [phase,Complex.norm_exp]

#print axioms Envelope.physical
#print axioms Envelope.starts
#print axioms phase_norm
end ADM.Cone.Volume.WKB
