import TorusAtlasDual

/-! # The analytic factorization removes the singular part of the dual -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeAtlas (reciprocal_sum)
def weakCoord : Coord →L[ℝ] Coord := hIn.prod (relax.comp fIn)

theorem weakCoord_apply (y : Coord) : weakCoord y = (y.1,lighter y.2) := rfl

theorem weak_sum (x : Sequence) :
    HasSum (fun i => x i • weakCoord (normalized i)) (weakCoord (0,x)) := by
  rw [HasSum,Metric.tendsto_nhds]
  intro ε hε
  have e := reciprocal_sum.tendsto_cofinite_zero.const_mul ‖x‖
  rw [mul_zero] at e
  have m := eventually_cofinite.mp (e.eventually (gt_mem_nhds (half_pos hε)))
  refine eventually_atTop.mpr ⟨m.toFinset,fun S hS => ?_⟩
  rw [dist_eq_norm,← show weakCoord (∑ i ∈ S, x i • normalized i) =
      ∑ i ∈ S, x i • weakCoord (normalized i) by rw [map_sum]; simp only [map_smul],
    weakCoord_apply,weakCoord_apply,Prod.mk_sub_mk,Prod.norm_def,max_lt_iff]
  constructor
  · simp [normalized,modeUnit,wave,Prod.fst_sum,hε]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro i
  rw [BoundedContinuousFunction.sub_apply,lighter_apply,lighter_apply,finite_apply]
  split
  · rw [sub_self,norm_zero]; exact (half_pos hε).le
  · rename_i hi
    have h : ‖x‖ * (1 / loss i) < ε / 2 := by
      by_contra e
      exact hi (hS (m.mem_toFinset.mpr e))
    rw [zero_div,zero_sub,norm_neg,norm_div,Real.norm_eq_abs (loss i),
      abs_of_pos (loss_pos i)]
    rw [← mul_div_assoc,mul_one] at h
    exact (div_le_div_of_nonneg_right (x.norm_coe_le_norm i) (loss_pos i).le).trans h.le

theorem weak_pair (D : Coord →L[ℝ] ℝ) (x : Sequence) :
    HasSum (fun i => coefficient x i * D (weakCoord (modeUnit i))) (D (weakCoord (0,x))) := by
  have e := (weak_sum x).mapL D
  refine e.congr_fun fun i => ?_
  rw [normalized,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,coefficient]
  ring

def X : Coord →L[ℝ] State := (0 : Coord →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Coord).prod 0)
def P : Coord →L[ℝ] State := (0 : Coord →L[ℝ] ℝ).prod ((0 : Coord →L[ℝ] Coord).prod
  (ContinuousLinearMap.id ℝ Coord))

theorem X_weak (y : Coord) : weaken (X y) = X (weakCoord y) := by
  change ((0:ℝ),weakCoord y,weakCoord 0) = (0,weakCoord y,0)
  rw [map_zero]

theorem P_weak (y : Coord) : weaken (P y) = P (weakCoord y) := by
  change ((0:ℝ),weakCoord 0,weakCoord y) = (0,0,weakCoord y)
  rw [map_zero]

variable (u : Atlas s c)

theorem Atlas.series (h : Ball s u.t d) (x : Sequence)
    (l : Coord →L[ℝ] State) (hl : ∀ y, weaken (l y) = l (weakCoord y)) (r : ℝ) :
    HasSum (fun i => coefficient x i * (r * fderiv ℝ u.H d (l (modeUnit i))))
      (r * fderiv ℝ u.H d (l (0,x))) := by
  have e : fderiv ℝ u.H d = (fderiv ℝ u.hw (weaken d)).comp weaken := by
    change fderiv ℝ (u.hw ∘ weaken) d = _
    rw [fderiv_comp d (u.analytic_hw h.relaxed).differentiableAt weaken.differentiableAt,
      weaken.fderiv]
  simp only [e,ContinuousLinearMap.comp_apply,hl]
  exact weak_pair (r • (fderiv ℝ u.hw (weaken d)).comp l) x

theorem Atlas.velocity_series (h : Ball s u.t d) (x : Sequence) :
    HasSum (fun i => coefficient x i * u.velocity d (modeUnit i))
      (u.velocity d (0,x)) := u.series h x TorusAtlas.P P_weak _

theorem Atlas.force_series (h : Ball s u.t d) (x : Sequence) :
    HasSum (fun i => coefficient x i * u.force d (modeUnit i))
      (u.force d (0,x)) := u.series h x TorusAtlas.X X_weak _

#print axioms weak_sum
#print axioms Atlas.velocity_series
#print axioms Atlas.force_series
end ADM.Quantum.TorusAtlas
