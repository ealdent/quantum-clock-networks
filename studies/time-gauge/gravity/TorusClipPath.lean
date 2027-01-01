import TorusClipTime
import TorusClipVariation

/-! # Norm continuity of each generator and the full Hamiltonian -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite (End physical_distance)
variable (ha : Window u a)

theorem energy_continuous : Continuous (energy b ρ ha) := by
  refine continuous_iff_continuousAt.mpr fun r =>
    (Metric.continuousAt_iff (β:=End) (α:=ℝ)).mpr fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := ha.modulus (half_pos he)
  obtain ⟨η,hη,ht⟩ := Metric.continuousAt_iff.mp ((time_cont s a).continuousAt (x:=r)) δ hδ
  refine ⟨η,hη,fun t htr => ?_⟩
  change ‖energy b ρ ha t - energy b ρ ha r‖ < ε
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  unfold energy
  apply physical_distance
  intro z
  exact (h _ _ (time_mem ha.pos s t) (time_mem ha.pos s r) (ht htr)
    _ _ (norm_bound ha.pos (rawQ b ρ b.unit z)) (norm_bound ha.pos (rawP b ρ b.unit z))).le

theorem finite_continuous (S : Finset Site) : Continuous (finite b ρ ha S) := by
  refine continuous_iff_continuousAt.mpr fun r =>
    (Metric.continuousAt_iff (β:=End) (α:=ℝ)).mpr fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := ha.modulus (half_pos he)
  obtain ⟨η,hη,ht⟩ := Metric.continuousAt_iff.mp ((time_cont s a).continuousAt (x:=r)) δ hδ
  refine ⟨η,hη,fun t htr => ?_⟩
  change ‖finite b ρ ha S t - finite b ρ ha S r‖ < ε
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  unfold finite
  apply physical_distance
  intro z
  let d := data b ρ ha.pos b.unit (time s a t) z
  have hd := domain_iff.mp (cutoff_mem S (data_mem b ρ ha.pos (time_mem ha.pos s t) b.unit z))
  have hx : ‖(cutoff S d).2.1‖ ≤ a := by rw [Prod.norm_def,max_le_iff]; exact hd.2.1
  have hp : ‖(cutoff S d).2.2‖ ≤ a := by rw [Prod.norm_def,max_le_iff]; exact hd.2.2
  exact (h _ _ (time_mem ha.pos s t) (time_mem ha.pos s r) (ht htr) _ _ hx hp).le

#print axioms energy_continuous
#print axioms finite_continuous

end ADM.Quantum.TorusAtlas.Clip
