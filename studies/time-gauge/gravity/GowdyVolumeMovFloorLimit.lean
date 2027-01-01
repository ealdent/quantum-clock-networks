import GowdyVolumeMovFloorRotor

/-! # Structure of any limiting moving-coordinate subtraction

The limiting rate is strictly increasing and has a uniform positive
lower bound on its slopes in the variable exp(2t) on each left ray.
In that variable the rate is concave. The integrated subtraction is
strictly convex in log area. -/
noncomputable section
namespace ADM.Gowdy.VolumeMovFloor
open Filter Set
open VolumeGraph (Refines fixed)
open VolumeMoving (physical physicalT physicalV physicalSplit)
open VolumeRotor (lattice)
open VolumeProp (Model)
open VolumeConvex (Split)
open VolumeSubtract (Cut optimal ground ground_lower ground_nonneg ground_vector physical_nontrivial)
open VolumeAccel (mean mean_add mean_scale)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

open VolumeFloor (primitive)

structure Limit (hbar : ℝ) (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  speed : VolumeSmooth.Limit (VolumeTrial.cost hbar 0) G g
  slope : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, a ≤ b → b ≤ t →
    c * (Real.exp (2*b) - Real.exp (2*a)) ≤ g b - g a
  concave : ConcaveOn ℝ (Ioi (0:ℝ)) (fun r => g (Real.log r/2))

namespace Limit
variable {hbar : ℝ} {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : Limit hbar G g)
include h

theorem along {φ : ℕ → ℕ} (hφ : StrictMono φ) : Limit hbar (G ∘ φ) g :=
  ⟨h.speed.along hφ,h.slope,h.concave⟩

theorem pointwise (t : ℝ) : Tendsto (fun i => G i t) atTop (𝓝 (g t)) :=
  h.speed.pointwise t

theorem uniform : TendstoLocallyUniformly G g atTop := h.speed.uniform

theorem continuous : Continuous g := h.speed.continuous

theorem lip : LocallyLipschitz g := h.speed.lip

theorem mono : Monotone g := h.speed.mono

theorem growth {a b : ℝ} (hab : a ≤ b) : g b ≤ Real.exp (2*(b-a)) * g a :=
  h.speed.growth hab

theorem upper (t : ℝ) : g t ≤ VolumeMoving.cost hbar t := by
  rw [VolumeMoving.cost,sq,← Real.exp_add,← two_mul]
  exact h.speed.upper t

theorem local_slope (s t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ t →
      c * (b-a) ≤ g b - g a := by
  obtain ⟨c,hc,he⟩ := h.slope t
  refine ⟨c * Real.exp (2*s) * 2,by positivity,?_⟩
  intro a b hsa hab hbt
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(b-a))) (Real.exp_pos (2*a)).le
  rw [← Real.exp_add,show 2*a+2*(b-a)=2*b by ring] at hp
  have hq := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show 2*s ≤ 2*a by linarith only [hsa]))
    (sub_nonneg.mpr hab)
  refine le_trans ?_ (he a b hab hbt)
  rw [mul_assoc c _ 2,mul_assoc c]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp,hq]) hc.le

theorem strict : StrictMono g := by
  intro a b hab
  obtain ⟨c,hc,hs⟩ := h.slope b
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr (Real.exp_lt_exp.mpr
    (show 2*a < 2*b by linarith only [hab])))).trans_le (hs a b hab.le le_rfl))

theorem pos (t : ℝ) : 0 < g t :=
  (h.speed.nonneg (t-1)).trans_lt (h.strict (sub_lt_self _ zero_lt_one))

theorem derivative (t : ℝ) : HasDerivAt (primitive g) (g t) t := h.speed.derivative t

theorem smooth : ContDiff ℝ 1 (primitive g) := h.speed.smooth

theorem convex : StrictConvexOn ℝ univ (primitive g) := by
  apply StrictMono.strictConvexOn_univ_of_deriv h.speed.differentiable.continuous
  rw [h.speed.deriv_eq]
  exact h.strict

theorem increasing : StrictMono (primitive g) :=
  strictMono_of_deriv_pos fun t => by rw [h.speed.deriv_eq]; exact h.pos t

end Limit

#print axioms Limit.speed
#print axioms Limit.slope
#print axioms Limit.concave

#print axioms Limit
#print axioms Limit.along
#print axioms Limit.pointwise
#print axioms Limit.uniform
#print axioms Limit.continuous
#print axioms Limit.lip
#print axioms Limit.mono
#print axioms Limit.growth
#print axioms Limit.upper
#print axioms Limit.local_slope
#print axioms Limit.strict
#print axioms Limit.pos
#print axioms Limit.derivative
#print axioms Limit.smooth
#print axioms Limit.convex
#print axioms Limit.increasing
end ADM.Gowdy.VolumeMovFloor
