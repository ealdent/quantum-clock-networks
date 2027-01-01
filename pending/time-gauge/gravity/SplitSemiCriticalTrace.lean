import SplitSemiCriticalSites

/-! # The outer potential term vanishes before vacuum evaluation -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat Three
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

def partMap (r : ℕ) : End →ₗ[ℂ] End :=
  (r.factorial : ℂ)⁻¹ • ((Repeat.act shiftTrace : Module.End ℂ End) ^ r)

theorem partMap_apply (r : ℕ) (X : End) : partMap r X = part r X := by
  rw [partMap, LinearMap.smul_apply, Module.End.pow_apply, part]

theorem part_density (j r : ℕ) (e : E) (f : R) :
    part r (density j e f) = smear (W.index j) f (localJet r e) := by
  have h (s : Cell (W.index j)) :
      partMap r ((expand (W.index j) e s).wick (Fock (W.index j))) = localJet r e s := by
    rw [partMap_apply, part, (trace_system j).iter, localJet, jetBlock, Block.wick_scale,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [density_smear, ← partMap_apply]
  simp only [smear, map_smul, map_sum, h]

attribute [local irreducible] kinetic potential

theorem part_potential_eight (j : ℕ) (f : R) :
    part 8 (density j potential f) = 0 := by
  have h (s : Cell (W.index j)) : localJet 8 potential s = 0 := by
    apply wick_zero
    intro u
    apply jetBlock_eval
    simp only [eval_expand]
    exact top_potential u s
  rw [part_density]
  simp only [smear, h, smul_zero, Finset.sum_const_zero]

theorem part_potential_seven (j : ℕ) :
    part 7 (density j potential c) =
    (-(lambda (W.index j) : ℂ)) • smear (W.index j) c trans := by
  rw [part_density]
  exact smear_cos_U7 _

private theorem smear_action (f : R) (O : Cell n → End) (Y : End) :
    Repeat.act (smear n f O) Y =
      (count n : ℂ)⁻¹ • ∑ x, (TorusSpace.eval (node n x) f : ℂ) • Repeat.act (O x) Y := by
  rw [act_flip, smear, map_smul, map_sum]
  simp only [map_smul]
  simp only [act_flip Y, smul_neg, Finset.sum_neg_distrib, neg_neg]

/-- The momentum produced by the first commutator is longitudinal. -/
theorem transverse_vanish (n : ℕ) (f g h : R) :
    Repeat.act (smear n f trans) (Repeat.act (smear n g K8) (smear n h trans)) = 0 := by
  rw [smear_action, smear_action, smear]
  simp only [map_smul, map_sum, act_8t, act_tp, smul_zero, Finset.sum_const_zero]

theorem outer_potential_vanish (j : ℕ) :
    part 22 (Repeat.act (density j potential c) (innerPair j)) = 0 := by
  have h := part_potential_eight j c
  rw [twenty_two (part_zero h (by decide)) (pair_sixteen j), h, Three.act_zero, zero_add,
    part_potential_seven, pair_fifteen, Three.act_scalar, map_smul,
    transverse_vanish, smul_zero, smul_zero]

#print axioms partMap
#print axioms partMap_apply
#print axioms part_density
#print axioms part_potential_eight
#print axioms part_potential_seven
#print axioms transverse_vanish
#print axioms outer_potential_vanish

end ADM.Split.Semi
