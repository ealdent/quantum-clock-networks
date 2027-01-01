import ChernTopBase
import InvariantPhaseSymbol

/-! # Top-weight kinetic contractions for arbitrary scalar interactions -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 200000

private theorem slope_smeared (f : R) (u : Interaction) :
    InvariantPhase.Slope (region.constant f * u.val) (region.constant f * u.slope) := by
  intro z v
  rw [Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,u.field,map_mul,mul_assoc]

theorem matter_mom (z : Q) (f : R) (u : Interaction) :
    region.mom z (smearedVolume f * u.val) = pack (InvariantPhase.covector z
      (region.constant f * u.val) (region.constant f * u.slope)) := by
  rw [smearedVolume,mul_comm (region.constant f) metric.v,mul_assoc]
  exact InvariantPhase.weighted_mom z (slope_smeared f u)

theorem kernel_matter (N f : R) (u : Interaction) (z : Q) :
    (kernel N).A z (region.mom z (smearedVolume f * u.val)) =
      pack (((-1/4:ℝ) • (N*(f*region.read z u.val))) • (g z).q,
        (1/2:ℝ) • (N*(f*region.read z u.slope))) := by
  rw [kernel_A,matter_mom,unpack_pack,InvariantPhase.action]
  simp only [map_mul,Region.read_const]

/-- On the integrated class the metric part of the symbol always points in
a conformal direction. No condition is imposed on the scalar part. -/
theorem kernel_formula (N : R) (z : Q) {a : L} (ha : Top a) :
    ∃ f r : R, (kernel N).A z (region.mom z a) = pack (f • (g z).q,r) := by
  obtain ⟨M,u,_,he⟩ := ha
  have e := congrArg (momentumAt z) he
  rw [momentumAt_label,momentumAt_label] at e
  change region.mom z a = region.mom z (smearedVolume M * u.val) at e
  rw [e,kernel_matter]
  exact ⟨_,_,rfl⟩

/-- Gravitational trace contraction plus the independent scalar derivative. -/
def coupled (u v : Interaction) : Interaction :=
  ((Interaction.const (-3/8)).product (u.product v)).plus
    ((Interaction.const (1/2)).product ((nextInteraction u).product (nextInteraction v)))

theorem coupled_val (u v : Interaction) :
    (coupled u v).val = constR L (-3/8) * (u.val * v.val) +
      constR L (1/2) * (u.slope * v.slope) := rfl

private theorem point_contract (z : Q) (N : R) (a da b db : L) :
    Symbol.contract (InvariantPhase.covector z a da)
        (Symbol.A (g z) N (InvariantPhase.covector z b db)) =
      (-3/8:ℝ) • ((N * region.read z a * region.read z b) * (g z).v) +
        (g z).v * region.read z da * ((1/2:ℝ) • (N * region.read z db)) := by
  rw [← volume_pair,InvariantPhase.action,volume_symbol]
  simp only [Symbol.contract,InvariantPhase.covector,volumeCovector,zero_mul,add_zero]

/-- Exact closure with arbitrary lapse and two independent spatial smearings. -/
theorem contract_matter (N f h : R) (u v : Interaction) :
    pairAt N (ofLabel (smearedVolume f * u.val)) (ofLabel (smearedVolume h * v.val)) =
      ofLabel (smearedVolume (N*f*h) * (coupled u v).val) := by
  apply Subtype.ext
  funext z
  rw [pairAt_eval,momentumAt_label,momentumAt_label,normal_A]
  change pairing (region.mom z (smearedVolume f * u.val))
      ((kernel N).A z (region.mom z (smearedVolume h * v.val))) =
    avg (region.read z (smearedVolume (N*f*h) * (coupled u v).val))
  rw [kernel_pairing,matter_mom,matter_mom,unpack_pack,unpack_pack,Symbol.test,point_contract]
  apply congrArg avg
  apply eval_ext
  intro x
  simp only [coupled_val,smearedVolume,constR,map_add,map_mul,Region.read_const,read_v,
    AlgHom.commutes,map_smul,smul_eq_mul,Algebra.algebraMap_self_apply]
  ring

theorem Top.contract (N : R) {a b : L} (ha : Top a) (hb : Top b) :
    Top ((normal (Interaction.const 0) 0 N).N a b) := by
  obtain ⟨f,u,_,he⟩ := ha
  obtain ⟨h,v,_,hf⟩ := hb
  refine ⟨N*f*h,coupled u v,smooth_interaction _,?_⟩
  change ofLabel (γ N a b) = _
  rw [← pairAt_label,he,hf,contract_matter]

#print axioms matter_mom
#print axioms kernel_matter
#print axioms kernel_formula
#print axioms coupled_val
#print axioms contract_matter
#print axioms Top.contract
end ADM.Quantum.Chern
