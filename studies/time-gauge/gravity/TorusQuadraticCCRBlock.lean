import TorusQuadraticCCRLink

/-! # Traveling-wave commutators, with both choices of sign -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a : ℝ} {x : Space} {n N : ℕ} {A : Finset Site} {i : Site}

namespace CCR

theorem block_down (s c : ℝ) (i j : Site) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    annihilation (.inr (i,b)) N (block s c j N t x) =
      block s c j N t (annihilation (.inr (i,b)) N x) +
      if j = i then
        (Pair.A (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,b)) N x +
        (Pair.B (Pair.gain s c i) t : ℂ) • creation (.inr (i,!b)) N 0 x
      else 0 := by
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul]
  rw [count_down _ _ hx (by omega),count_down _ _ hx (by omega),
    link_lower_raise _ _ hx hn,link_lower_lower _ _ hx hn]
  by_cases h : j = i
  · subst j
    cases b <;> simp [Pair.left,Pair.right,smul_add] <;> abel
  simp [Pair.left,Pair.right,h,Ne.symm h]

theorem block_up (s c : ℝ) (i j : Site) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+3 ≤ N) :
    block s c j N t (creation (.inr (i,b)) N 0 x) =
      creation (.inr (i,b)) N 0 (block s c j N t x) +
      if j = i then
        (Pair.A (Pair.gain s c i) t : ℂ) • creation (.inr (i,b)) N 0 x +
        (Pair.B (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,!b)) N x
      else 0 := by
  simp only [block,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul]
  rw [count_up _ _ hx (by omega),count_up _ _ hx (by omega),
    link_raise_raise _ _ hx hn,link_raise_lower _ _ hx hn]
  by_cases h : j = i
  · subst j
    cases b <;> simp [Pair.left,Pair.right,smul_add] <;> abel
  simp [Pair.left,Pair.right,h,Ne.symm h]

end CCR

theorem core_annihilation (s c : ℝ) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    core s c A N t (annihilation (.inr (i,b)) N x) -
      annihilation (.inr (i,b)) N (core s c A N t x) =
      -((Pair.A (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,b)) N x +
        (Pair.B (Pair.gain s c i) t : ℂ) • creation (.inr (i,!b)) N 0 x) := by
  simp only [core,ContinuousLinearMap.sum_apply,map_sum,CCR.block_down _ _ _ _ _ _ hx hn]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hi,sub_add_eq_sub_sub,sub_self,zero_sub]

theorem core_creation (s c : ℝ) (hi : i ∈ A) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hn : n+3 ≤ N) :
    core s c A N t (creation (.inr (i,b)) N 0 x) -
      creation (.inr (i,b)) N 0 (core s c A N t x) =
      (Pair.A (Pair.gain s c i) t : ℂ) • creation (.inr (i,b)) N 0 x +
      (Pair.B (Pair.gain s c i) t : ℂ) • annihilation (.inr (i,!b)) N x := by
  simp only [core,ContinuousLinearMap.sum_apply,map_sum,CCR.block_up _ _ _ _ _ _ hx hn]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hi,add_sub_cancel_left]

#print axioms core_annihilation
#print axioms core_creation

end ADM.Quantum.Osgood.Quadratic
