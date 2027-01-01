import GowdyFlowDerivativeCore

/-! # The entire hierarchy of spatial derivatives on the Gowdy circle

Each pair of differentiated data evolves by the same exact Cauchy flow.
No momentum constraint is needed on any member of the hierarchy.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy.Data
open Set Real Filter Back
open scoped ContDiff Topology ENat
set_option maxHeartbeats 790000

variable {s t : ℝ} {d e d' : Data}

/-- Differentiate both the field and its canonical momentum on the initial slice. -/
def spatial (d : Data) (hg : ContDiff ℝ ∞ d.g) (hp : ContDiff ℝ ∞ d.p) (k : ℕ) : Data where
  g := deriv^[k] d.g
  p := deriv^[k] d.p
  g2 := (ContDiff.iterate_deriv k hg).of_le (WithTop.coe_le_coe.mpr le_top)
  p1 := (ContDiff.iterate_deriv k hp).of_le (WithTop.coe_le_coe.mpr le_top)

variable (hd : d.Circle) (hg : ContDiff ℝ ∞ d.g) (hp : ContDiff ℝ ∞ d.p)

theorem spatial_zero : d.spatial hg hp 0 = d := by
  exact Data.ext (fun _ => rfl) (fun _ => rfl)

theorem spatial_g (k : ℕ) : deriv (d.spatial hg hp k).g = (d.spatial hg hp (k+1)).g :=
  (Function.iterate_succ_apply' deriv k d.g).symm

theorem spatial_p (k : ℕ) : deriv (d.spatial hg hp k).p = (d.spatial hg hp (k+1)).p :=
  (Function.iterate_succ_apply' deriv k d.p).symm

include hd

theorem spatial_circle (k : ℕ) : (d.spatial hg hp k).Circle := by
  induction k with
  | zero => rw [spatial_zero]; exact hd
  | succ k ih => exact circle_deriv ih (spatial_g hg hp k) (spatial_p hg hp k)

theorem dx_spatial_solution (hs : 0 < s) (k : ℕ) (q : ℝ × ℝ) (hq : 0 < q.1) :
    dx ((d.spatial hg hp k).solution s) q = (d.spatial hg hp (k+1)).solution s q :=
  dx_solution_eq (spatial_circle hd hg hp k) (spatial_g hg hp k) (spatial_p hg hp k) hs q hq

theorem iterate_dx_solution (hs : 0 < s) (k : ℕ) :
    EqOn (dx^[k] (d.solution s)) ((d.spatial hg hp k).solution s) halfPlane := by
  induction k with
  | zero => rw [spatial_zero]; exact fun _ _ => rfl
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    exact (dx_congr (fun _ h => ih h) q hq).trans (dx_spatial_solution hd hg hp hs k q hq)

theorem flow_iterate_deriv (hs : 0 < s) (ht : 0 < t) (k : ℕ) :
    deriv^[k] (d.flow hs ht).g = ((d.spatial hg hp k).flow hs ht).g ∧
    deriv^[k] (d.flow hs ht).p = ((d.spatial hg hp k).flow hs ht).p := by
  induction k with
  | zero => rw [spatial_zero]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
    exact flow_deriv (spatial_circle hd hg hp k) (spatial_g hg hp k) (spatial_p hg hp k) hs ht

omit hd in
private theorem smooth_of_iterate {f : ℝ → ℝ} (h : ∀ k : ℕ, ContDiff ℝ 1 (deriv^[k] f)) :
    ContDiff ℝ ∞ f := by
  have hr (n k : ℕ) : ContDiff ℝ n (deriv^[k] f) := by
    induction n generalizing k with
    | zero => exact (h k).of_le (by simp)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨(h k).differentiable le_rfl, by simp, ?_⟩
      rw [← Function.iterate_succ_apply' deriv k f]
      exact ih (k+1)
  exact contDiff_infty.mpr fun n => hr n 0

include hg hp in
theorem flow_smooth (hs : 0 < s) (ht : 0 < t) :
    ContDiff ℝ ∞ (d.flow hs ht).g ∧ ContDiff ℝ ∞ (d.flow hs ht).p := by
  constructor
  · apply smooth_of_iterate
    intro k
    rw [(flow_iterate_deriv hd hg hp hs ht k).1]
    exact ((d.spatial hg hp k).flow hs ht).g2.of_le (by norm_num)
  · apply smooth_of_iterate
    intro k
    rw [(flow_iterate_deriv hd hg hp hs ht k).2]
    exact ((d.spatial hg hp k).flow hs ht).p1

theorem flow_spatial (hs : 0 < s) (ht : 0 < t) (k : ℕ) :
    (d.flow hs ht).spatial (flow_smooth hd hg hp hs ht).1 (flow_smooth hd hg hp hs ht).2 k =
      (d.spatial hg hp k).flow hs ht := by
  have h := flow_iterate_deriv hd hg hp hs ht k
  exact Data.ext (congrFun h.1) (congrFun h.2)

#print axioms spatial
#print axioms spatial_zero
#print axioms spatial_g
#print axioms spatial_p
#print axioms spatial_circle
#print axioms dx_spatial_solution
#print axioms iterate_dx_solution
#print axioms flow_iterate_deriv
#print axioms flow_smooth
#print axioms flow_spatial

end ADM.Gowdy.Cauchy.Data
