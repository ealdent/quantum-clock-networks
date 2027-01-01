import WickScaleEffects

/-!
Three exact ensemble probabilities at the output. The two vacuum readings
set the basis and phase of the single binary interference effect. The same
pair can supply the existing feedback law throughout the control window.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}
open Binary

abbrev Sample := (ℝ × ℝ) × ℝ

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

/-- The control law may use the same two vacuum probes at every time. -/
theorem control_pair (c r : ℝ) : P.applied e c r =
    P.controlAt (freeRate e (freePair e (Torus.state e c r))) := by
  rw [applied, freeRate_eq, Torus.signed_rate]

def slopeAt (R : ℝ) : ℂ := P.referenceSlope (standard R)

theorem slopeAt_ne (R : ℝ) : P.slopeAt R ≠ 0 := P.detects _ (standard_ne R)

def analyzer (R : ℝ) : fixed e →ₗ[ℂ] fixed e :=
  balanced (Torus.state e (-4*R) 0) (g.excited e (-4*R) 0)
    (P.slopeAt R / (‖P.slopeAt R‖:ℂ))

theorem analyzer_effect (R : ℝ) : Effect (P.analyzer e R) := balanced_effect _ _ _

def sample (x y : fixed e) : Sample :=
  let a := freePair e x
  (a, prob (P.analyzer e (freeRate e a)) y)

def admissible (w : Sample) : Prop :=
  w.1.1 ∈ Icc (0:ℝ) 1 ∧ w.1.2 ∈ Icc (0:ℝ) 1 ∧ w.2 ∈ Icc (0:ℝ) 1

theorem sample_valid {x y : fixed e} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    admissible (P.sample e x y) := by
  have member {A : fixed e →ₗ[ℂ] fixed e} (h : Effect A) {ψ : fixed e} (hψ : ‖ψ‖ = 1) :
      prob A ψ ∈ Icc (0:ℝ) 1 := by
    simpa only [hψ,one_pow,mem_Icc] using h ψ
  exact ⟨member (Torus.probe_effect e 0 1 1) hx, member (Torus.probe_effect e 0 1 (-1)) hx,
    member (P.analyzer_effect e _) hy⟩

/-- Postprocessing of the binary interference probability. -/
def projectSample (w : Sample) : ℝ :=
  (w.2 - 1/2) / ‖P.slopeAt (freeRate e w.1)‖

theorem sample_law (H : Drive s t c f) (a : ℝ) :
    P.projectSample e (P.sample e (H.preparation e t 0) (H.preparation e t a)) =
      (observe e (H.preparation e t) g a / P.slopeAt (DeSitter.rate c t)).re := by
  unfold projectSample sample
  dsimp only
  rw [(H.trials e).start, freeRate_eq, analyzer, quadrature (hp:=Torus.unit _ _ _)
    (hq:=g.unit _ _ _) (ho:=excited_perp _ _ _ _) (hz:=P.slopeAt_ne _) (hψ:=(H.trials e).unit a)]
  unfold observe
  rw [(H.trials e).start, Torus.signed_rate]

/-- The predicted scalar response uses the chosen sign reference only. -/
def prediction (R : ℝ) : ℝ → ℝ := projected (P.referenceDrive (standard_ne R)) e g

theorem prediction_congr {R S : ℝ} (h : standard R = standard S) :
    P.prediction e R = P.prediction e S := by
  have H (i j : ℝ) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i = j) :
      projected (P.referenceDrive hi) e g = projected (P.referenceDrive hj) e g := by
    subst j
    rfl
  exact H _ _ (standard_ne _) (standard_ne _) h

theorem prediction_bound {R a b : ℝ} (ha : |a| ≤ P.cutoff e) (hb : |b| ≤ P.cutoff e) :
    |a-b| / 2 ≤ |P.prediction e R a - P.prediction e R b| ∧
    |P.prediction e R a - P.prediction e R b| ≤ (3/2) * |a-b| :=
  projected_bilipschitz _ _ _ (P.detects (standard R) (standard_ne R))
    (ha.trans (P.cutoff_le e R)) (hb.trans (P.cutoff_le e R))

theorem calibrated_sample (hc : c ≠ 0) (h : History s t (P.applied e c)) (a : ℝ) :
    let Y := (P.physical e hc h).preparation e t
    P.projectSample e (P.sample e (Y 0) (Y a)) =
      P.prediction e (DeSitter.rate c t) (|hubble c| * a) := by
  dsimp only
  rw [P.sample_law, P.calibrated_observe e hc h, P.prediction_congr e (standard_rate c t),
    slopeAt, standard_rate]
  rfl

end Protocol
#print axioms Protocol.sample_valid
#print axioms Protocol.calibrated_sample
#print axioms Protocol.prediction_bound
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
