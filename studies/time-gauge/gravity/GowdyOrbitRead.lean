import GowdyOrbitReadExact
import GowdyOrbitReadHistory

/-! # Exact and asymptotic tests in the physical history space -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open ArealLabel Physical
open scoped ContDiff InnerProductSpace
variable {u v : ℝ → ℝ} {s r : ℝ}
variable (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
  (hv : ContDiff ℝ 1 v) (pv : Function.Periodic v (2*Real.pi))

open Beam (circumference circumference_pos)
open scoped Interval

include hs hu pu hv pv in
theorem finite_overlap (r : ℝ) : 0 < ‖⟪full s v r,full s u r⟫_ℂ‖^2 := by
  have hx := finite_label hs hv pv
  have hy := finite_label hs hu pu
  unfold full
  rw [OrbitLimit.prepared_inner hx hy,Complex.norm_real,Real.norm_eq_abs]
  have hi := OrbitLimit.integrand_cont hx hy r
  apply sq_pos_of_pos
  apply abs_pos.mpr
  apply ne_of_gt
  exact div_pos (div_pos (intervalIntegral.integral_pos circumference_pos hi.continuousOn
    (fun _ _ => (Real.exp_pos _).le)
    ⟨0,Set.left_mem_Icc.mpr circumference_pos.le,Real.exp_pos _⟩) circumference_pos)
      (mul_pos (OrbitLimit.weight_pos hx _) (OrbitLimit.weight_pos hy _))

include hs hu pu hv pv in
theorem add_mean (hr : r ≠ 0) :
    OrbitFourier.mean v = OrbitFourier.mean u ∧
      ‖⟪full s v r,full s u r⟫_ℂ‖^2 = 1 ↔ ∃ δ, ∀ x, v x = u (x+δ) := by
  rw [same_ray hs hu pu hv pv hr,←OrbitFourier.mean_orbit_iff hu.continuous pu hv.continuous pv,
    Equivalent,←OrbitFourier.orbit_iff hu.continuous pu hv.continuous pv]
  rfl

open Weyl (Time)
variable (s₀ : Time)

def chance (s T : Time) (u v : ℝ → ℝ) (r : ℝ) :=
  ‖selectRay s T (full s.val v r) (history s (full s.val u r))‖^2

theorem chance_eq (T : Time) (u v : ℝ → ℝ) (r : ℝ) :
    chance s₀ T u v r = ‖⟪full s₀.val v r,full s₀.val u r⟫_ℂ‖^2 :=
  select_born s₀ T (full_unit _ _ _) _

include hu pu hv pv in
theorem distinguish (T : Time) (hr : r ≠ 0) (he : ¬ Equivalent u v) :
    chance s₀ T v v r = 1 ∧ 0 < chance s₀ T u v r ∧ chance s₀ T u v r < 1 := by
  refine ⟨select_certain _ _ (full_unit _ _ _),?_⟩
  rw [chance_eq]
  exact ⟨finite_overlap s₀.property hu pu hv pv r,
    false_positive s₀.property hu pu hv pv hr he⟩

include hu pu hv pv in
theorem reliable (T : ℝ → Time) (he : ¬ Equivalent u v) :
    Tendsto (fun r => chance s₀ (T r) u v r) atTop (𝓝 0) := by
  simp only [chance_eq]
  exact full_separated s₀.property hu pu hv pv he

#print axioms finite_overlap
#print axioms add_mean
#print axioms chance_eq
#print axioms distinguish
#print axioms reliable

end ADM.Gowdy.OrbitRead
