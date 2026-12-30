import WickScaleAccuracy

/-!
At reference-rate endpoints even the interference analyzer can be chosen
in advance, one per sign. The timing of the window remains rate-conditioned.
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

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

/-- Rate-based switching is possible at the same two chosen rates on an
entire sign branch, regardless of the magnitude of the background. -/
theorem triggered_run (hc : c ≠ 0) :
    let d := standard (hubble c)
    ∃ s t, History s t (P.applied e c) ∧
      freeRate e (freePair e (Torus.state e c s)) = DeSitter.rate d (-1) ∧
      freeRate e (freePair e (Torus.state e c t)) = DeSitter.rate d 1 := by
  let L := dial (standard_ne _) (standard_positive hc)
  have h (a : ℝ) :
      freeRate e (freePair e (Torus.state e c (L.inverse a))) =
        DeSitter.rate (standard (hubble c)) a := by
    rw [freeRate_eq, ← L.equal_rate, L.right_inv]
  refine ⟨L.inverse (-1), L.inverse 1, ?_, h (-1), h 1⟩
  rw [P.signal]
  exact L.runs (standard_ne _) (P.large _ (standard_ne _))

/-- The known reference vacuum data and the single unknown effect probability. -/
def referenceRecord (e : Catalog) (d b : ℝ) : Sample :=
  (freePair e (Torus.state e d 1), b)

def triggerEffect (d : ℝ) := P.analyzer e (DeSitter.rate d 1)

theorem trigger_effect (d : ℝ) : Effect (P.triggerEffect e d) := P.analyzer_effect e _

/-- A single binary analyzer probability once the sign and stop trigger
are set. Its operator is independent of both c and the duration. -/
def triggerProb (d M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c)) : ℝ :=
  prob (P.triggerEffect e d) ((P.physical e hc h).preparation e t (P.coupling e M))

theorem trigger_record (hd : d ≠ 0) (M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c))
    (ht : DeSitter.rate c t = DeSitter.rate d 1) :
    P.experiment e M hc h = referenceRecord e d (P.triggerProb e d M hc h) := by
  have h0 : Torus.state e c t = Torus.state e d 1 := by
    rw [Torus.state,Torus.state, ← at_rate e t hc,ht,at_rate e 1 hd]
  unfold experiment sample
  dsimp only
  rw [((P.physical e hc h).trials e).start, h0, freeRate_eq]
  rfl

theorem trigger_read (hd : d ≠ 0) {M : ℝ} (hc : c ≠ 0) (hM : |hubble c| ≤ M)
    (h : History s t (P.applied e c)) (ht : DeSitter.rate c t = DeSitter.rate d 1) :
    P.finiteReport e M (referenceRecord e d (P.triggerProb e d M hc h)) = (c,t) := by
  rw [← P.trigger_record e hd M hc h ht, P.finite_read e hc hM h]

theorem trigger_accuracy (hd : d ≠ 0) {M : ℝ} (hc : c ≠ 0) (hM : |hubble c| ≤ M)
    (h : History s t (P.applied e c)) (ht : DeSitter.rate c t = DeSitter.rate d 1)
    (b : ℝ) (n : ℕ) :
    |P.estimateH e M (referenceRecord e d b) n - hubble c| ≤
      ((1/2:ℝ)^n * P.cutoff e +
        2 * (|b - P.triggerProb e d M hc h| / ‖P.slopeAt (DeSitter.rate d 1)‖)) /
      P.coupling e M := by
  have he := P.estimateH_bound e hc hM h (referenceRecord e d b) n
    (by rw [referenceRecord]; dsimp only; rw [freeRate_eq,ht])
  rw [P.trigger_record e hd M hc h ht, ht] at he
  exact he

end Protocol
#print axioms Protocol.triggered_run
#print axioms Protocol.trigger_read
#print axioms Protocol.trigger_accuracy
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
