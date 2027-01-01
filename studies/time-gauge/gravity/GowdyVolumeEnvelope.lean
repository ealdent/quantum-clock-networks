import GowdyVolumeEnvelopeEnergy

/-! # A uniform upper energy bound for lattice volume dynamics

The bound holds on the full lattice space and on its cyclically invariant
subspace, for either sign of k. It has no dependence on the site count,
operator norms, spectral cutoff or inverse scale. Backwards evolution
requires no exponential loss. All statements are pointwise in k.
-/
noncomputable section
namespace ADM.Gowdy.VolumeEnvelope
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeGraph
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

theorem forward {k : ℝ} (hk : k ≠ 0) {a t : ℝ} (hat : a ≤ t) (x : E) :
    energy A t (U (model A) k a t x) ≤
      Real.exp (4*(t-a)) * (3 * energy A a x + 2 * k^2 * ‖x‖^2) := by
  have hi := (comparison A k t (U (model A) k a t x)).1
  change _ ≤ 2 * tracked A k a x t at hi
  have hf := tracked_forward A hk hat x
  have hu := mul_le_mul_of_nonneg_left (comparison A k a x).2 (Real.exp_pos (4*(t-a))).le
  linarith only [hi,hf,hu]

theorem backward {k : ℝ} (hk : k ≠ 0) {a t : ℝ} (hta : t ≤ a) (x : E) :
    energy A t (U (model A) k a t x) ≤ 3 * energy A a x + 2 * k^2 * ‖x‖^2 := by
  have hi := (comparison A k t (U (model A) k a t x)).1
  change _ ≤ 2 * tracked A k a x t at hi
  linarith only [hi,tracked_backward A hk hta x,(comparison A k a x).2]

theorem window {k : ℝ} (hk : k ≠ 0) {a t w : ℝ} (hw : 0 ≤ w) (ht : t - a ≤ w) (x : E) :
    energy A t (U (model A) k a t x) ≤
      Real.exp (4*w) * (3 * energy A a x + 2 * k^2 * ‖x‖^2) := by
  have hc : 0 ≤ energy A a x := C_pos A a x
  have hm : 0 ≤ 3 * energy A a x + 2 * k^2 * ‖x‖^2 := by positivity
  rcases le_total a t with he | he
  · exact (forward A hk he x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by norm_num))) hm)
  · exact (backward A hk he x).trans (le_mul_of_one_le_left hm
      (Real.one_le_exp (by positivity)))

theorem physical_energy (t : ℝ) (x : fixed A) :
    (⟪x,(physical A).C t x⟫_ℂ).re = energy A t x.val := by
  change (⟪(x:E),((physical A).C t x:E)⟫_ℂ).re = _
  rw [physical_C,energy]

theorem physical_forward {k : ℝ} (hk : k ≠ 0) {a t : ℝ} (hat : a ≤ t) (x : fixed A) :
    (⟪U (physical A) k a t x,(physical A).C t (U (physical A) k a t x)⟫_ℂ).re ≤
      Real.exp (4*(t-a)) * (3 * (⟪x,(physical A).C a x⟫_ℂ).re + 2 * k^2 * ‖x‖^2) := by
  rw [physical_energy,physical_energy,physical_U]
  exact forward A hk hat x.val

theorem physical_backward {k : ℝ} (hk : k ≠ 0) {a t : ℝ} (hta : t ≤ a) (x : fixed A) :
    (⟪U (physical A) k a t x,(physical A).C t (U (physical A) k a t x)⟫_ℂ).re ≤
      3 * (⟪x,(physical A).C a x⟫_ℂ).re + 2 * k^2 * ‖x‖^2 := by
  rw [physical_energy,physical_energy,physical_U]
  exact backward A hk hta x.val

theorem physical_window {k : ℝ} (hk : k ≠ 0) {a t w : ℝ}
    (hw : 0 ≤ w) (ht : t - a ≤ w) (x : fixed A) :
    (⟪U (physical A) k a t x,(physical A).C t (U (physical A) k a t x)⟫_ℂ).re ≤
      Real.exp (4*w) * (3 * (⟪x,(physical A).C a x⟫_ℂ).re + 2 * k^2 * ‖x‖^2) := by
  rw [physical_energy,physical_energy,physical_U]
  exact window A hk hw ht x.val

/-- Both the start and end of the trajectory can vary throughout the strip. -/
theorem physical_strip {k : ℝ} (hk : k ≠ 0) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : fixed A) :
    (⟪U (physical A) k s t x,(physical A).C t (U (physical A) k s t x)⟫_ℂ).re ≤
      Real.exp (4*(b-a)) * (3 * (⟪x,(physical A).C s x⟫_ℂ).re + 2 * k^2 * ‖x‖^2) :=
  physical_window A hk (sub_nonneg.mpr (hs.1.trans hs.2)) (sub_le_sub ht.2 hs.1) x

theorem physical_interval {k : ℝ} (hk : k ≠ 0) {a b t : ℝ}
    (ht : t ∈ Icc a b) (x : fixed A) :
    (⟪U (physical A) k a t x,(physical A).C t (U (physical A) k a t x)⟫_ℂ).re ≤
      Real.exp (4*(b-a)) * (3 * (⟪x,(physical A).C a x⟫_ℂ).re + 2 * k^2 * ‖x‖^2) :=
  physical_strip A hk (left_mem_Icc.mpr (ht.1.trans ht.2)) ht x

#print axioms forward
#print axioms backward
#print axioms window
#print axioms physical_energy
#print axioms physical_forward
#print axioms physical_backward
#print axioms physical_window
#print axioms physical_strip
#print axioms physical_interval

end ADM.Gowdy.VolumeEnvelope
