import WickScaleProjection
import TensorCubicLaboratory

/-! Calibration at the two sign references and a uniform nonzero coupling. -/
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

theorem ratio_standard (c : ℝ) : c / standard (hubble c) = |hubble c| := by
  unfold standard
  split
  · rename_i h
    rw [abs_of_pos h, hubble]
    ring
  · rename_i h
    rw [abs_of_nonpos (not_lt.mp h), hubble]
    ring

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

theorem referenceDrive (hd : d ≠ 0) : Drive (-1) 1 d (shape (P.choice d)) := by
  refine ⟨(tone_history (P.large d hd)).toBump,hd,fun r => ?_⟩
  rw [shape, Complex.conj_ofReal]

def referenceSlope (d : ℝ) := calibration d (P.choice d) g

theorem calibrated_observe (hc : c ≠ 0) (h : History s t (P.applied e c)) (α : ℝ) :
    observe e ((P.physical e hc h).preparation e t) g α =
      responseAt (P.referenceDrive (standard_ne (hubble c))) e g (|hubble c| * α) := by
  let d := standard (hubble c)
  have hd : d ≠ 0 := standard_ne _
  have hr : 0 < c/d := standard_positive hc
  have hs : History s t (schedule d (P.choice d) c) := by
    rw [← P.signal e c]
    exact h
  have hm : ∀ i j, matrix e s t c (P.applied e c) i j =
      ((c/d : ℝ):ℂ) * matrix e (-1) 1 d (shape (P.choice d)) i j := by
    rw [P.signal e c]
    exact (dial hd hr).full_matrix hc hd e (P.large _ hd) hs
  rw [← ratio_standard c]
  exact observe_scale e (P.physical e hc h) (P.referenceDrive hd) hr.ne' hm g α

/-- Both sign references are fixed in advance. -/
def cutoff : ℝ := min
  (safeRadius (P.referenceDrive (show (-4:ℝ) ≠ 0 by norm_num)) e g)
  (safeRadius (P.referenceDrive (show (4:ℝ) ≠ 0 by norm_num)) e g)

theorem cutoff_pos : 0 < P.cutoff e := by
  apply lt_min
  · exact safeRadius_pos _ _ _ (P.detects _ (by norm_num))
  · exact safeRadius_pos _ _ _ (P.detects _ (by norm_num))

theorem cutoff_le (R : ℝ) : P.cutoff e ≤
    safeRadius (P.referenceDrive (standard_ne R)) e g := by
  have h (d : ℝ) (hd : d ≠ 0) (h : d = standard R) :
      P.cutoff e ≤ safeRadius (P.referenceDrive hd) e g := by
    unfold standard at h
    split at h <;> subst d
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact h _ (standard_ne R) rfl

/-- One coupling for *all* nonzero backgrounds in the specified range. -/
def coupling (M : ℝ) := P.cutoff e / (1 + |M|)

theorem coupling_pos (M : ℝ) : 0 < P.coupling e M :=
  div_pos (P.cutoff_pos e) (by positivity)

theorem inside {M x : ℝ} (hx : |x| ≤ M) :
    |x * P.coupling e M| ≤ P.cutoff e := by
  rw [abs_mul, abs_of_pos (P.coupling_pos e M), coupling, ← mul_div_assoc,
    div_le_iff₀ (by positivity : 0 < 1 + |M|), mul_comm |x|]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) (P.cutoff_pos e).le

end Protocol
#print axioms Protocol.calibrated_observe
#print axioms Protocol.cutoff_pos
#print axioms Protocol.inside
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
