import TorusSharpCeiling

/-! # Simultaneous optimal launch for wave cost and sharp shear -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

open AntiWick.Infinite.Packet (power)
open AntiWick.Infinite.Packet.Charge (occupationLaw eventually_probability)
open AntiWick.Infinite.Packet.Cost (L1At expectation)
open AntiWick.Infinite.Occupation (fock_mass)
variable {M : ℝ}


open AntiWick.Infinite

theorem Ceiling.noExcess (hc : Ceiling M ψ) (hp : Localized α ψ) : NoExcess α ψ := by
  apply (exact_iff hp hc.finite).mpr
  refine tendsto_finset_sum _ (fun i _ => ?_)
  rw [Metric.tendsto_nhds]
  intro δ hd
  filter_upwards [hc.deviation hp i (half_pos hd),self_mem_nhdsWithin] with h he hh
  rw [Real.dist_eq]
  have hs := (he.mean (hp.unit h hh)).2
  unfold expectation at hs
  simp only [countWeight,← tsum_mul_left,mul_assoc] at hs ⊢
  exact hs.trans_lt (half_lt_self hd)

/-- One and the same launch can saturate both requirements. -/
theorem joint_budget {B : ℝ} :
    (∃ ψ : ℝ → ↥neutral, Localized α ψ ∧ Packet.Cost.Within ψ B ∧ NoExcess α ψ) ↔
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧ Packet.Cost.Within ψ B := by
  refine ⟨fun ⟨φ,hp,hb,_⟩ => ⟨φ,hp,hb⟩,fun hb => ?_⟩
  obtain ⟨ha,hle⟩ := Packet.Cost.mean_iff.mp hb
  obtain ⟨φ,hp,_,_,hf⟩ := Packet.Cost.global_endpoint ha
  have hcap : Ceiling (power α) φ := fun h _ μ hm => (hf h μ hm).1
  refine ⟨φ,hp,?_,hcap.noExcess hp⟩
  intro δ hd
  filter_upwards [Packet.Cost.caps_within hp (Eventually.of_forall hf) δ hd] with h hh E
  exact (hh E).trans (add_le_add_right hle _)

#print axioms Ceiling.noExcess
#print axioms joint_budget

end ADM.Quantum.Sharp.Free
