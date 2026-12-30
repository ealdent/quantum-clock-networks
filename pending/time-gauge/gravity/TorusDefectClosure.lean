import TorusDefectStar

/-! # Operator norm closure of the allowed observables -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End)
variable {j : I} {B : ℝ → End}

theorem deviation_compare (j : I) (B A : ℝ → End) (θ : ℝ) (p : Finset Site × ℝ) :
    deviation j B θ p ≤ deviation j A θ p + 2*‖B p.2-A p.2‖ := by
  let P := probe p.1 j θ p.2
  have hu : ‖P‖ ≤ 1 := probe_norm ..
  have he (X Y : End) : P * X - X * P =
      (P*Y-Y*P) + (P*(X-Y) - (X-Y)*P) := by
    rw [sub_mul,mul_sub]
    abel
  change ‖P * B p.2 - B p.2 * P‖ ≤ _
  rw [he _ (A p.2),two_mul]
  apply (norm_add_le (_ : End) (_ : End)).trans
  refine add_le_add le_rfl ((norm_sub_le (_ : End) (_ : End)).trans ?_)
  exact add_le_add ((norm_mul_le P (B p.2-A p.2)).trans
    (mul_le_of_le_one_left (norm_nonneg (B p.2-A p.2)) hu))
    ((norm_mul_le (B p.2-A p.2) P).trans (mul_le_of_le_one_right (norm_nonneg (B p.2-A p.2)) hu))

theorem Regular.approx (hf : ∀ ε > 0, ∃ A : ℝ → End, Regular j A ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ‖B h - A h‖ ≤ ε) : Regular j B := by
  constructor
  · obtain ⟨A,⟨⟨C,hC⟩,_⟩,hA⟩ := hf 1 zero_lt_one
    refine ⟨1+C,?_⟩
    filter_upwards [hC,hA] with h hc ha
    exact (norm_le_norm_sub_add (B h) (A h)).trans (add_le_add ha hc)
  intro θ
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨A,ha,hA⟩ := hf (ε/4) (by positivity)
  filter_upwards [small_h.eventually hA,(ha.small θ).eventually (gt_mem_nhds
    (half_pos he))] with p hp hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by exact norm_nonneg (_ : End))]
  exact lt_of_le_of_lt (deviation_compare j B A θ p)
    (by linarith only [hp,hq])

#print axioms deviation_compare
#print axioms Regular.approx

end ADM.Quantum.TorusAtlas.Clip.Defect
