import WickScaleShots

/-!
Simultaneous finite-shot Hubble and time accuracy on nonzero compact
rate bands. The added lower bound is used only in converting to time.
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
open MeasureTheory (IsProbabilityMeasure measureReal_mono)
open ADM.Cone.Volume.Read.Trials

/-- Convert the known stop rate and an estimate of H to proper time. -/
def stopTime (d H : ℝ) := Real.log (DeSitter.rate d 1 / H) / H

theorem stop_time (hc : c ≠ 0) (ht : DeSitter.rate c t = DeSitter.rate d 1) :
    stopTime d (hubble c) = t := by
  rw [stopTime, ← ht, readTime hc]

private theorem stop_modulus {m M ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (hd : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, m ≤ |x| → |x| ≤ M → |y-x| ≤ δ →
      |stopTime d y - stopTime d x| ≤ ε := by
  let K := Icc (-(M+1)) (M+1) ∩ {x : ℝ | m/2 ≤ |x|}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_abs)
  have hn : ∀ x ∈ K, x ≠ 0 := by
    intro x hx he
    have hx' : m/2 ≤ |x| := hx.2
    rw [he,abs_zero] at hx'
    linarith
  have hr : DeSitter.rate d 1 ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hd) (by norm_num : (4:ℝ) ≠ 0)) (size_pos d 1).ne'
  have hf : ContinuousOn (stopTime d) K :=
    ((continuousOn_const.div continuousOn_id hn).log
      (fun x hx => div_ne_zero hr (hn x hx))).div continuousOn_id hn
  obtain ⟨ρ,hρ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨min (ρ/2) (min 1 (m/2)),by positivity,?_⟩
  intro x y hl hb hc
  obtain ⟨ha,hc⟩ := le_min_iff.mp hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc
  have hy : |y| ≤ M+1 := by linarith [abs_sub_abs_le_abs_sub y x]
  have hy' : m/2 ≤ |y| := by
    have e := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at e
    linarith
  have ky : y ∈ K := ⟨abs_le.mp hy,hy'⟩
  have kx : x ∈ K := ⟨abs_le.mp (by linarith),show m/2 ≤ |x| by linarith⟩
  have hxy := hu y ky x kx (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at hxy
  exact hxy.le

theorem clock_modulus {m M ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R x y : ℝ, m ≤ |x| → |x| ≤ M → |y-x| ≤ δ →
      max |y-x| |stopTime (standard R) y - stopTime (standard R) x| ≤ ε := by
  obtain ⟨a,ha,h₁⟩ := stop_modulus (M:=M) hm hε (show (-4:ℝ) ≠ 0 by norm_num)
  obtain ⟨b,hb,h₂⟩ := stop_modulus (M:=M) hm hε (show (4:ℝ) ≠ 0 by norm_num)
  refine ⟨min ε (min a b),by positivity,?_⟩
  intro R x y hl hu hi
  obtain ⟨he,hi⟩ := le_min_iff.mp hi
  refine max_le he ?_
  unfold standard
  split
  · exact h₁ x y hl hu (le_min_iff.mp hi).1
  · exact h₂ x y hl hu (le_min_iff.mp hi).2

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

/-- One fixed nonzero interaction strength and one fixed binary detector per
branch. The same shot and iteration counts work over the entire band. -/
theorem clock_shots {m M ε η : ℝ} (hm : 0 < m) (hε : 0 < ε) (hη : 0 < η) :
    ∃ n N : ℕ, 0 < N ∧ ∀ c : ℝ, ∀ hc : c ≠ 0, m ≤ |hubble c| → |hubble c| ≤ M →
      let d := standard (hubble c)
      ∃ s t, ∃ h : History s t (P.applied e c),
        let b := P.triggerProb e d M hc h
        freeRate e (freePair e (Torus.state e c s)) = DeSitter.rate d (-1) ∧
        freeRate e (freePair e (Torus.state e c t)) = DeSitter.rate d 1 ∧
        IsProbabilityMeasure (shots N b) ∧
        (shots N b).real {x | let y := P.estimateH e M (referenceRecord e d (average (yes N) x)) n
                              ε < max |y - hubble c| |stopTime d y - t|} ≤ η := by
  obtain ⟨δ,hδ,hu⟩ := clock_modulus (M:=M) hm hε
  obtain ⟨n,N,hN,hh⟩ := P.triggered_shots e M hδ hη
  refine ⟨n,N,hN,?_⟩
  intro c hc hl hb
  let d := standard (hubble c)
  obtain ⟨s,t,h,hi,hf,hμ,ht⟩ := hh c hc hb
  haveI := hμ
  refine ⟨s,t,h,hi,hf,hμ,?_⟩
  rw [freeRate_eq] at hf
  apply le_trans _ ht
  refine measureReal_mono ?_
  intro x hx
  simp only [mem_setOf_eq] at hx ⊢
  by_contra! hδ'
  have hz := hu (hubble c) (hubble c) _ hl hb hδ'
  rw [stop_time hc hf] at hz
  exact (not_lt.mpr hz) hx

end Protocol
#print axioms clock_modulus
#print axioms Protocol.clock_shots
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
