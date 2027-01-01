import TorusParityInitial

/-! # A common finite delay and a fixed strict margin against the entire competitor class -/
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

variable {A : Family} {p : ℝ → ↥neutral} {C M : ℝ}

def Distinct (k : Site) (A : Family) (κ s : ℝ) (p : ℝ → ↥neutral)
    (i j : Site) (D M η h : ℝ) : Prop :=
  0 < h ∧ ‖launch k (p h)‖ = 1 ∧
    7*η ≤ |reading k A κ s h (p h) D - 1/2| ∧
    ∀ (B : Family) (l : ℝ), Limited i j k B l s h D M →
      |reading k B l s h (p h) D - 1/2| ≤ 2*η

theorem delay {r w : ℝ} (hr : 0 < r) (hw : w ≠ 0) (M : ℝ) :
    ∃ D : ℝ, 0 < D ∧ D ≤ r ∧ 2*M^2*D < |w|/16 := by
  have h : Tendsto (fun d => 2*M^2*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul (2*M^2))
  have hp := div_pos (abs_pos.mpr hw) (show (0:ℝ) < 16 by norm_num)
  have hv' : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hu' : ∀ᶠ d : ℝ in 𝓝[>] 0, d ≤ r := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)
  obtain ⟨D,hD,hu,hv⟩ := (hv'.and (hu'.and (h.eventually (gt_mem_nhds hp)))).exists
  exact ⟨D,hD,hu,hv⟩

theorem contrast_at_delay (t : Test u a i j k d) (hp : Input b ρ i j k d C p)
    (ha : Correct u b ρ i j k d A) (hm : 0 ≤ M) :
    ∃ D > 0, ∃ η > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Distinct k A (-4/c) s p i j D M η h := by
  let w := WaveRead.tone u i j k d/2
  have hw : w ≠ 0 := div_ne_zero (tone_ne t) (by norm_num)
  obtain ⟨r,hr,hq⟩ := parity_clock t hp ha
  obtain ⟨D,hD,hu,hv⟩ := delay hr hw M
  let η := |w|/16 * D
  have he : 0 < η := mul_pos (div_pos (abs_pos.mpr hw) (by norm_num)) hD
  refine ⟨D,hD,η,he,?_⟩
  filter_upwards [hq,self_mem_nhdsWithin,hp.finite,
    (fair t hp ha).eventually (Metric.ball_mem_nhds _ he)] with h hramp hh hf h0
  rw [Real.dist_eq] at h0
  have hx := hp.localizes.unit h hh
  have hy : OnTriangle i j k (p h) := fun μ hμ => (hf.1.2 μ hμ).2
  refine ⟨hh,(launch_norm k _).trans hx,?_,?_⟩
  · have hs := hramp.separation D ⟨by linarith,by linarith⟩ _ hramp.center
    rw [at_zero,sub_zero,abs_of_pos hD] at hs
    have h8 : 8*η ≤ |reading k A (-4/c) s h (p h) D - chance k (launch k (p h))| :=
      le_trans (le_of_eq (show 8*η = |w|/2 * D by unfold η; ring)) hs
    linarith only [h8,h0,
      abs_sub_le (reading k A (-4/c) s h (p h) D) (1/2) (chance k (launch k (p h))),
      abs_sub_comm (1/2) (chance k (launch k (p h)))]
  intro B l hb
  have hs := suppression t.triad hx hy hh hD.le hm hb
  have h2 : 2*M^2*D^2 ≤ η := by
    rw [show 2*M^2*D^2 = 2*M^2*D*D by ring]
    exact mul_le_mul_of_nonneg_right hv.le hD.le
  exact (abs_sub_le _ (chance k (launch k (p h))) _).trans
    ((add_le_add (hs.trans h2) h0.le).trans_eq (two_mul η).symm)

#print axioms delay
#print axioms contrast_at_delay

end ADM.Quantum.TorusAtlas.Clip.WaveParity
