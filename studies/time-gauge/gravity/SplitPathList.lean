import SplitPathScale

/-! # Finite paths of microscopic translations -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit


/-- The time-weighted sum of a finite list of lapse-duration pairs. -/
def effective (p : List (R × ℝ)) : R := (p.map fun a => a.2 • a.1).sum

/-- The leftmost list entry is the leftmost operator, so the rightmost acts first. -/
def pathOp (p : List (R × ℝ)) (j : ℕ) : Slice.Pair.Op Space :=
  (p.map fun a => D a.1 j a.2).prod

theorem path_norm (p : List (R × ℝ)) (j : ℕ) (x : Space) : ‖pathOp p j x‖ = ‖x‖ := by
  induction p with
  | nil => simp [pathOp]
  | cons a p ih =>
    rw [show pathOp (a::p) j = D a.1 j a.2 * pathOp p j by
      simp only [pathOp,List.map_cons,List.prod_cons],ContinuousLinearMap.mul_apply,D_norm,ih]

theorem path_append (p q : List (R × ℝ)) (j : ℕ) :
    pathOp (p++q) j = pathOp p j * pathOp q j := by
  simp only [pathOp,List.map_append,List.prod_append]

theorem effective_append (p q : List (R × ℝ)) :
    effective (p++q) = effective p + effective q := by
  simp only [effective,List.map_append,List.sum_append]

theorem path_limit (p : List (R × ℝ)) (x : Space) :
    Tendsto (fun j => ‖pathOp p j x - D (effective p) j 1 x‖) atTop (𝓝 0) := by
  induction p with
  | nil => simp [pathOp,effective,D_zero]
  | cons a p ih =>
    have h₁ := compose (a.2 • a.1) (effective p) x
    simp only [D_smul,mul_one] at h₁
    have h₂ := ih.add h₁
    rw [zero_add] at h₂
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h₂
    have hcons : pathOp (a::p) j = D a.1 j a.2 * pathOp p j := by
      simp only [pathOp,List.map_cons,List.prod_cons]
    have he : effective (a::p) = a.2 • a.1 + effective p := by
      simp only [effective,List.map_cons,List.sum_cons]
    rw [hcons,he,ContinuousLinearMap.mul_apply,←dist_eq_norm,←dist_eq_norm,←dist_eq_norm]
    exact (dist_triangle _ (D a.1 j a.2 (D (effective p) j 1 x)) _).trans_eq
      (by rw [D_dist])

/-- Fixed input may be replaced by any sequence converging in norm. -/
theorem path_moving (p : List (R × ℝ)) {x : Space} {u : ℕ → Space}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j => ‖pathOp p j (u j) - D (effective p) j 1 x‖) atTop (𝓝 0) := by
  have hh := (hu.sub (tendsto_const_nhds (x:=x))).norm.add (path_limit p x)
  rw [sub_self,norm_zero,zero_add] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pathOp p j x) _).trans_eq ?_
  rw [←map_sub,path_norm]

/-- Two paths of the same effective lapse give the same asymptotic output. -/
theorem path_eq_limit {p q : List (R × ℝ)} (he : effective p = effective q) (x : Space) :
    Tendsto (fun j => ‖pathOp p j x - pathOp q j x‖) atTop (𝓝 0) := by
  have hh := (path_limit p x).add (path_limit q x)
  rw [he,zero_add] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hh
  rw [norm_sub_rev (pathOp q j x)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem path_closed {p : List (R × ℝ)} (hp : effective p = 0) (x : Space) :
    Tendsto (fun j => pathOp p j x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [hp,D_zero,ContinuousLinearMap.one_apply] using path_limit p x

#print axioms effective
#print axioms pathOp
#print axioms path_norm
#print axioms path_append
#print axioms effective_append
#print axioms path_limit
#print axioms path_moving
#print axioms path_eq_limit
#print axioms path_closed
end ADM.Split.Finite
