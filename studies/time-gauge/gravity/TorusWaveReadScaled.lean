import TorusWaveReadRisk

/-! # Reading the leading Einstein coefficient on a fixed range of scaled times -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (balanced balanced_unit probability probability_stable)
variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}
  {A : Family} {L K κ ν ε : ℝ}

theorem reference_cont : Continuous (fun x : ℝ × ℝ => reference x.1 x.2) := by
  apply continuous_pi
  intro e
  cases e <;> simp only [reference,fringe,second] <;> fun_prop

theorem scale_reference (ν d v : ℝ) : reference ν (v/d^3) = reference (ν/d^3) v := by
  funext i
  cases i <;> simp only [reference,fringe,second,div_mul_eq_mul_div,mul_div_assoc]

theorem close_reference (ν D : ℝ) (he : 0 < ε) :
    ∀ᶠ m in 𝓝 ν, ∀ v ∈ Icc 0 D, ‖reference m v - reference ν v‖ ≤ ε := by
  have hu := ((isCompact_closedBall ν 1).prod (isCompact_Icc (a:=(0:ℝ)) (b:=D))).uniformContinuousOn_of_continuous
    reference_cont.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [Metric.ball_mem_nhds ν hδ,Metric.closedBall_mem_nhds ν zero_lt_one]
    with m hm hm' v hv
  have hx : dist (m,v) (ν,v) < δ := by rw [Prod.dist_eq,dist_self]; exact max_lt hm hδ
  rw [← dist_eq_norm]
  exact (hd (m,v) ⟨hm',hv⟩ (ν,v) ⟨Metric.mem_closedBall_self zero_le_one,hv⟩ hx).le

theorem approx_reference (ha : Window u a) (t : Triad i j k) (hn : leading u i j k ≠ 0)
    (D : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ v ∈ Icc 0 D,
      ‖reference (tone u i j k d) (v/d^3) - reference (cubic u i j k) v‖ ≤ ε := by
  filter_upwards [(coefficient ha t hn).eventually (close_reference _ D he)] with d hd v hv
  rw [scale_reference]
  exact hd _ hv

#print axioms close_reference
#print axioms approx_reference

end ADM.Quantum.TorusAtlas.Clip.WaveRead
