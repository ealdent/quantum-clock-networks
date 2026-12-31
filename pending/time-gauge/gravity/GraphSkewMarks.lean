import GraphSkewSymbol

/-! # Each polarization is tested on a dense family of movable marks -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

open Curvature (Frame Marks)

variable {X C : Type} [TopologicalSpace X]

/-- Shift = b W. The density hypotheses are about the material marks,
independently of the choice of W. -/
structure ChartData (X C : Type) where
  point : ℕ → X
  color : ℕ → C
  T : C → X → Mat
  g : X → Frame
  scale : I → ℕ → ℂ
  phase : I → ℕ → ℂ

namespace ChartData

variable (v : ChartData X C)

structure Good [Fintype C] : Prop where
  dense : ∀ c, Dense (v.point '' {i | v.color i = c})
  continuous : ∀ c, Continuous (v.T c)
  metric : Continuous (fun y => (v.g y).b)
  spans : ∀ y, ∃ a : C → ℂ, ∑ c, a c • v.T c y = (v.g y).q
  scale : ∀ k i, v.scale k i ≠ 0

def amp (i : ℕ) := v.T (v.color i) (v.point i)
def Y (W : X → Vec ℂ) (y : X) := applyVec (v.g y).b (W y)
def value (k : I) (p : Entry) (i : ℕ) := v.scale k i * atEntry p (v.amp i)
def response (W : X → Vec ℂ) (K : ℂ) (k : I) (p : Entry) (i : ℕ) :=
  K * v.scale k i * atEntry p (slope k (v.amp i) (v.Y W (v.point i)))

variable [Fintype C] {W : X → Vec ℂ} {K : ℂ}

theorem collapse (hg : v.Good) (hW : Continuous W)
    (h : ∀ i, applyVec (v.amp i) (v.Y W (v.point i)) = 0) :
    ∀ y, W y = 0 := by
  have hy : Continuous (v.Y W) := by
    have := hg.metric
    unfold Y applyVec
    fun_prop
  have ht (c) (y) : applyVec (v.T c y) (v.Y W y) = 0 := by
    have hc : Continuous (fun x => applyVec (v.T c x) (v.Y W x)) := by
      have := hg.continuous c
      unfold applyVec
      fun_prop
    have hs : v.point '' {i | v.color i = c} ⊆ {x | applyVec (v.T c x) (v.Y W x) = 0} := by
      rintro _ ⟨i,hi,rfl⟩
      change v.color i = c at hi
      rw [← hi]
      exact h i
    exact closure_minimal hs (isClosed_eq hc continuous_const) (hg.dense c y)
  intro y
  obtain ⟨a,ha⟩ := hg.spans y
  have hw : applyVec (v.g y).q (v.Y W y) = W y := funext (sum_hit _ _ (v.g y).reverse (W y))
  rw [← hw,← ha]
  funext j
  simp only [applyVec,sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  simp only [mul_assoc,← mul_sum]
  exact mul_eq_zero_of_right _ (congrFun (ht c y) j)

theorem detect (hg : v.Good) (hW : Continuous W) (hk : K ≠ 0)
    (h : ∀ k p r i, (-v.response W K k p i) * v.value k r i +
      v.value k p i * v.response W K k r i = 0) : ∀ y, W y = 0 := by
  apply v.collapse hg hW
  intro i
  apply polarized
  intro k p r
  have he : K * v.scale k i ^ 2 * minor (v.amp i)
      (slope k (v.amp i) (v.Y W (v.point i))) p r = 0 := by
    have eq := h k p r i
    unfold value response at eq
    unfold minor
    linear_combination eq
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hk (pow_ne_zero 2 (hg.scale _ _)))

end ChartData

#print axioms ChartData.collapse
#print axioms ChartData.detect

end ADM.GraphKinematics.Skew
