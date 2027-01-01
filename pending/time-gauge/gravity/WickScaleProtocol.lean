import WickScaleIteration

/-!
A finite output protocol at one fixed nonzero coupling on the genuine
parity-selected pulse group. The control still uses the rate history.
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

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

/-- A vacuum ensemble and a single positive coupling, fixed before c is known. -/
def experiment (M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c)) : Sample :=
  let Y := (P.physical e hc h).preparation e t
  P.sample e (Y 0) (Y (P.coupling e M))

theorem experiment_valid (M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c)) :
    admissible (P.experiment e M hc h) :=
  P.sample_valid e ((P.physical e hc h).trials e |>.unit _)
    ((P.physical e hc h).trials e |>.unit _)

theorem experiment_rate (M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c)) :
    freeRate e (P.experiment e M hc h).1 = DeSitter.rate c t := by
  unfold experiment sample
  dsimp only
  rw [((P.physical e hc h).trials e).start, freeRate_eq]

theorem experiment_signal (M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c)) :
    P.projectSample e (P.experiment e M hc h) =
      P.prediction e (DeSitter.rate c t) (|hubble c| * P.coupling e M) :=
  P.calibrated_sample e hc h _

/-- The known protocol, rate bound and three real probabilities are all
the decoder consumes. -/
def finiteReport (M : ℝ) (w : Sample) : ℝ × ℝ :=
  let R := freeRate e w.1
  let x := P.inverse e R (P.projectSample e w)
  let c' := standard R * (x / P.coupling e M)
  (c', Real.log (R / hubble c') / hubble c')

theorem finite_read {M : ℝ} (hc : c ≠ 0) (hM : |hubble c| ≤ M)
    (h : History s t (P.applied e c)) :
    P.finiteReport e M (P.experiment e M hc h) = (c,t) := by
  have hx := P.inside e (show abs |hubble c| ≤ M by rw [abs_abs]; exact hM)
  have he : standard (DeSitter.rate c t) *
      (|hubble c| * P.coupling e M / P.coupling e M) = c := by
    rw [standard_rate, mul_div_cancel_right₀ _ (P.coupling_pos e M).ne', ← ratio_standard,
      mul_div_cancel₀ _ (standard_ne _)]
  unfold finiteReport
  dsimp only
  rw [P.experiment_rate, P.experiment_signal, P.inverse_exact e hx, he, readTime hc]

theorem finite_injective {M : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hM : |hubble c| ≤ M) (hM' : |hubble d| ≤ M)
    (h : History s t (P.applied e c)) (h' : History u v (P.applied e d))
    (he : P.experiment e M hc h = P.experiment e M hd h') :
    c = d ∧ t = v := by
  have hq := congrArg (P.finiteReport e M) he
  rw [P.finite_read e hc hM h, P.finite_read e hd hM' h'] at hq
  exact Prod.mk.inj hq

end Protocol

/-- There exists one triangle protocol for every nonzero signed expansion
with the supplied bound. A complete switched interval exists for each
background, and the same decoder works on every such interval. -/
theorem finite_triangle (e : Catalog) :
    ∃ P : Protocol (family 0), ∀ M : ℝ, 0 < P.coupling e M ∧
      ∀ c : ℝ, ∀ hc : c ≠ 0, |hubble c| ≤ M →
      (∃ s t, History s t (P.applied e c)) ∧
      ∀ s t (h : History s t (P.applied e c)),
        Protocol.admissible (P.experiment e M hc h) ∧
        P.finiteReport e M (P.experiment e M hc h) = (c,t) := by
  obtain ⟨P⟩ := design e (family 0) fundamental
  refine ⟨P, fun M => ⟨P.coupling_pos e M,fun c hc hM => ?_⟩⟩
  obtain ⟨s,t,h,_⟩ := P.realizes e hc
  exact ⟨⟨s,t,h⟩,fun _ _ hh => ⟨P.experiment_valid e M hc hh, P.finite_read e hc hM hh⟩⟩

#print axioms Protocol.finite_read
#print axioms Protocol.finite_injective
#print axioms finite_triangle
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
