import TorusParityDynamics

/-! # An exact zero-current test versus a nonzero calibrated Einstein current -/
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

variable {A : Family} {p : ℝ → ↥neutral} {C κ h : ℝ}

theorem zero_slope (t : Triad i j k) {x : ↥neutral} (hx : OnTriangle i j k x)
    (hh : 0 < h) (hB : (A h).H s ∈ Alternatives i j k) :
    deriv (reading k A κ s h x) 0 = 0 := by
  rw [initial _ _ _ _ _ hh,offset_zero t hx hB]
  simp

theorem slope_limit (ht : Triad i j k) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) :
    Tendsto (fun h => deriv (reading k A (-4/c) s h (p h)) 0)
      (𝓝[>] 0) (𝓝 (WaveRead.tone u i j k d/2)) := by
  have hh := ((Complex.continuous_re.tendsto _).comp (difference ht hp ha)).div_const 2
  have hm := hh.const_mul (-4/c)
  rw [Complex.ofReal_re,← mul_div_assoc] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h he
  exact (initial k A _ _ _ he).symm

theorem initial_mem (k : Site) (A : Family) (κ s h v : ℝ) {x : ↥neutral} (hx : ‖x‖ = 1) :
    reading k A κ s h x v ∈ Icc 0 1 :=
  chance_mem k (by rw [path_norm,launch_norm,hx])

theorem at_zero (k : Site) (A : Family) (κ s h : ℝ) (x : ↥neutral) :
    reading k A κ s h x 0 = chance k (launch k x) := by
  rw [reading,path_start]

#print axioms zero_slope
#print axioms slope_limit
#print axioms initial_mem
#print axioms at_zero

end ADM.Quantum.TorusAtlas.Clip.WaveParity
