import Formal.ClockStationarySettings
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
A finite family of complex phase coordinates on a bounded real interval.
Translation acts by a real linear map on their convex hull.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {G : Type} (ω : G → ℝ)

def point (t : ℝ) (i : G) := rotation (ω i) t

def arc (T : ℝ) := point ω '' Set.Icc 0 T
def body (T : ℝ) := convexHull ℝ (arc ω T)

theorem longer {T S : ℝ} (h : T ≤ S) : body ω T ⊆ body ω S :=
  convexHull_mono (Set.image_mono (Set.Icc_subset_Icc_right h))

def translate (ω : G → ℝ) (r : ℝ) : (G → ℂ) →ₗ[ℝ] (G → ℂ) where
  toFun z i := z i * point ω r i
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' a x := funext fun i => smul_mul_assoc a (x i) (point ω r i)

theorem shift {T r : ℝ} (h : 0 ≤ r) {z : G → ℂ} (g : z ∈ body ω T) :
    translate ω r z ∈ body ω (T+r) := by
  have d : (translate ω r) '' arc ω T ⊆ arc ω (T+r) := by
    rintro _ ⟨_,⟨t,⟨m,k⟩,rfl⟩,rfl⟩
    exact ⟨t+r,⟨add_nonneg m h,add_le_add_right k r⟩,funext fun i => rotation_add _ _ _⟩
  apply convexHull_mono d
  rw [← LinearMap.image_convexHull]
  exact ⟨z,g,rfl⟩

def delay (x : ℝ) := Real.pi/|x|

theorem delay_nn (x : ℝ) : 0 ≤ delay x := by unfold delay; positivity

theorem reversed {x : ℝ} (h : x ≠ 0) : rotation x (delay x) = -1 := by
  rcases h.lt_or_gt with q|q
  · have g : x * delay x = -Real.pi := by rw [delay,abs_of_neg q]; field_simp
    rw [rotation,g,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have g : x * delay x = Real.pi := by rw [delay,abs_of_pos q]; field_simp
  rw [rotation,g,Complex.exp_pi_mul_I]

end ClockNetwork.FiniteDial
