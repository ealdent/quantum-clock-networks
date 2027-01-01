import TorusQuadraticCCRBase

/-! # Commutators with the number and opposite-sign pair terms -/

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

private theorem one_up (j : AllMode) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    creation j N 2 x = creation j N 0 x := by
  apply lp.ext
  funext μ
  by_cases hj : j ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hj
    by_cases hν : x ν = 0
    · simp [creation_cons,raised,hν]
    have h := hx ν hν
    rw [creation_cons,creation_cons,if_pos (by omega),if_pos (by omega)]
  rw [creation_absent _ _ _ _ hj,creation_absent _ _ _ _ hj]

private theorem one_down (j : AllMode) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    (creation j N 2).adjoint x = annihilation j N x := by
  apply lp.ext
  funext μ
  rw [annihilation,creation_adjoint,creation_adjoint]
  by_cases h : x (j ::ₘ μ) = 0
  · simp [h]
  have hμ := hx _ h
  rw [Multiset.card_cons] at hμ
  rw [if_pos (by omega),if_pos (by omega)]

theorem link_up (j : Site) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    link j N x = creation (Pair.left j) N 0 (creation (Pair.right j) N 0 x) := by
  rw [link,ContinuousLinearMap.mul_apply,one_up _ hx hn]

theorem link_down (j : Site) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    (link j N).adjoint x = annihilation (Pair.right j) N (annihilation (Pair.left j) N x) := by
  rw [link,adjoint_mul,ContinuousLinearMap.mul_apply]
  exact one_down _ (annihilation_cap _ N hx) hn

theorem count_down (i j : AllMode) (hx : ParticleCap x n) (hn : n ≤ N) :
    annihilation i N (countPlus j N x) =
      countPlus j N (annihilation i N x) + if i = j then annihilation i N x else 0 := by
  change annihilation i N (annihilation j N (creation j N 0 x)) =
    annihilation j N (creation j N 0 (annihilation i N x)) + _
  rw [annihilation_swap,annihilation_creation i j hx hn,map_add]
  split
  next he => rw [he]
  rw [map_zero]

theorem count_up (i j : AllMode) (hx : ParticleCap x n) (hn : n+1 ≤ N) :
    countPlus j N (creation i N 0 x) =
      creation i N 0 (countPlus j N x) + if i = j then creation i N 0 x else 0 := by
  change annihilation j N (creation j N 0 (creation i N 0 x)) =
    creation i N 0 (annihilation j N (creation j N 0 x)) + _
  rw [creation_swap,annihilation_creation j i (creation_cap j N 0 hx) hn]
  by_cases h : i = j
  · subst j; rw [if_pos rfl]
  rw [if_neg h,if_neg (Ne.symm h)]

theorem link_raise_raise (i : AllMode) (j : Site) (hx : ParticleCap x n) (hn : n+3 ≤ N) :
    link j N (creation i N 0 x) = creation i N 0 (link j N x) := by
  rw [link_up _ (creation_cap i N 0 hx) (by omega),link_up _ hx (by omega),
    creation_swap (Pair.right j) i,creation_swap (Pair.left j) i]

theorem link_lower_lower (i : AllMode) (j : Site) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    annihilation i N ((link j N).adjoint x) = (link j N).adjoint (annihilation i N x) := by
  rw [link_down _ hx hn,link_down _ (annihilation_cap i N hx) hn,
    annihilation_swap i (Pair.right j),annihilation_swap i (Pair.left j)]

theorem link_lower_raise (i : AllMode) (j : Site) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    annihilation i N (link j N x) =
      link j N (annihilation i N x) +
      (if i = Pair.left j then creation (Pair.right j) N 0 x else 0) +
      (if i = Pair.right j then creation (Pair.left j) N 0 x else 0) := by
  rw [link_up _ hx hn,link_up _ (annihilation_cap i N hx) hn,
    annihilation_creation i _ (creation_cap _ _ _ hx) (by omega),
    annihilation_creation i _ hx (by omega),map_add]
  by_cases h : i = Pair.right j
  · rw [if_pos h,if_pos h]
    exact add_right_comm _ _ _
  rw [if_neg h,if_neg h,map_zero]
  exact add_right_comm _ _ _

theorem link_raise_lower (i : AllMode) (j : Site) (hx : ParticleCap x n) (hn : n+3 ≤ N) :
    (link j N).adjoint (creation i N 0 x) =
      creation i N 0 ((link j N).adjoint x) +
      (if i = Pair.left j then annihilation (Pair.right j) N x else 0) +
      (if i = Pair.right j then annihilation (Pair.left j) N x else 0) := by
  rw [link_down _ (creation_cap _ _ _ hx) (by omega),link_down _ hx (by omega),
    annihilation_creation _ i hx (by omega),map_add,
    annihilation_creation _ i (annihilation_cap _ _ hx) (by omega)]
  by_cases h : i = Pair.left j
  · subst i
    rw [if_pos rfl,if_pos rfl,if_neg (Pair.distinct j),if_neg (Ne.symm (Pair.distinct j))]
    exact add_right_comm _ _ _
  rw [if_neg h,if_neg (Ne.symm h),map_zero]
  by_cases h' : i = Pair.right j
  · subst i; rw [if_pos rfl]; exact add_right_comm _ _ _
  rw [if_neg h',if_neg (Ne.symm h')]

#print axioms count_up
#print axioms count_down
#print axioms link_raise_raise
#print axioms link_lower_lower
#print axioms link_lower_raise
#print axioms link_raise_lower
end CCR

end ADM.Quantum.Osgood.Quadratic
