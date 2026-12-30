import TorusParityVariation

/-! # One setting with a common interval, a signed rate and no vacuum component -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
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

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (Ramp)
variable {A : Family} {p : ℝ → ↥neutral} {C : ℝ}

theorem full_slope (ht : Triad i j k) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) :
    Tendsto (fun z : ℝ × ℝ => deriv (reading k A (-4/c) s z.1 (p z.1)) z.2)
      zoom (𝓝 (WaveRead.tone u i j k d/2)) := by
  have ht' : Tendsto Prod.fst zoom (𝓝[>] (0:ℝ)) := tendsto_fst
  have h := (drift k ha.1 (ha.2 low) (-4/c) hp.localizes.unit).add
    ((slope_limit ht hp ha).comp ht')
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h

theorem parity_clock (t : Test u a i j k d) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) :
    ∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Ramp (reading k A (-4/c) s h (p h)) 0 r (WaveRead.tone u i j k d/2) := by
  let w := WaveRead.tone u i j k d/2
  have hn : w ≠ 0 := div_ne_zero (tone_ne t) (by norm_num)
  have he : ∀ᶠ y in 𝓝 w, |y-w| < |w|/2 :=
    (Metric.ball_mem_nhds w (half_pos (abs_pos.mpr hn)) :
      ∀ᶠ y in 𝓝 w, y ∈ Metric.ball w (|w|/2))
  obtain ⟨Q,hQ,T,hT,hQT⟩ :=
    eventually_prod_iff.mp ((full_slope t.triad hp ha).eventually he)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  rw [Real.closedBall_eq_Icc] at hs
  refine ⟨r,hr,?_⟩
  filter_upwards [hQ,self_mem_nhdsWithin] with h hh hh'
  exact ⟨hr,hn,fun v => (derivative _ _ _ _ _ hh' v).differentiableAt,fun _ hv => hQT hh (hs hv)⟩

#print axioms full_slope
#print axioms parity_clock

end ADM.Quantum.TorusAtlas.Clip.WaveParity
