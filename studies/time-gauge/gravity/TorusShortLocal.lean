import TorusShortSlope

/-! # A two-sided local inverse with a common scaled slope bound -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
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

variable {s c a : ℝ} {u : Atlas s c}

open TorusRead (Ramp window)
variable {A : Family} {α β : Labels} {L K κ : ℝ} {p q : ℝ → ↥neutral}

theorem ramp (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K)
    (hp : Localized α p) (hq : Localized β q) (ho : ∀ h > 0, ⟪p h,q h⟫_ℂ = 0)
    (hκ : κ ≠ 0) (hne : L ≠ K) :
    ∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Ramp (scan A κ s (quad p q) (plus p q) h) 0 r (κ*(L-K)/2) := by
  let w := κ*(L-K)/2
  have hn : w ≠ 0 := div_ne_zero (mul_ne_zero hκ (sub_ne_zero.mpr hne)) (by norm_num)
  have he : ∀ᶠ y in 𝓝 w, |y-w| < |w|/2 :=
    (Metric.ball_mem_nhds w (half_pos (abs_pos.mpr hn)) :
      ∀ᶠ y in 𝓝 w, y ∈ Metric.ball w (|w|/2))
  obtain ⟨Q,hQ,T,hT,hQT⟩ :=
    eventually_prod_iff.mp ((slope ha hl hk hp hq ho κ).eventually he)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  rw [Real.closedBall_eq_Icc] at hs
  refine ⟨r,hr,?_⟩
  filter_upwards [hQ,self_mem_nhdsWithin] with h hh hh'
  exact ⟨hr,hn,fun v => (scan_derivative _ _ _ _ _ hh' v).differentiableAt,
    fun _ hv => hQT hh (hs hv)⟩

#print axioms ramp

end ADM.Quantum.TorusAtlas.Clip.Short
