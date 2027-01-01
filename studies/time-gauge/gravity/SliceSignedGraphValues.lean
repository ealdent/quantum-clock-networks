import SliceSignedGraphGram
import SliceSignedPlaneFirst

/-! # The explicit characteristic Hessian is the mixed raised metric -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {F : Ω → Frame} {z : Jet} (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
    (i : (ℝ × ℝ) →L[ℝ] Cov) (hi : Function.Injective i)

theorem graph_square (x : ℝ × ℝ) (ht : slant z ((F ξ₀).n z) (i x) 1 ∈ Multi.common F) (ξ : Ω) :
    (speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1)^2 =
      ((graph H hz ξ₀ i hi).r ξ)^2 * (graph H hz ξ₀ i hi).Q x ξ := by
  have hr := timeForm_ne (hz ξ₀) (hz ξ)
  rw [slant_square (normal_adapted (hz ξ₀) rfl) (hz ξ) (ht ξ), Plane.Q_apply,
    graph_c, graph_M, graph_r]
  field_simp

theorem graph_product (x v : ℝ × ℝ) (ht : slant z ((F ξ₀).n z) (i x) 1 ∈ Multi.common F) (ξ : Ω) :
    speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1 *
      i v (pull (F ξ₀) z ((F ξ).n (slant z ((F ξ₀).n z) (i x) 1))) =
      ((graph H hz ξ₀ i hi).r ξ)^2 * (graph H hz ξ₀ i hi).B x v ξ := by
  have hr := timeForm_ne (hz ξ₀) (hz ξ)
  rw [mixed_speed (normal_adapted (hz ξ₀) rfl) (hz ξ) (ht ξ), Plane.B_apply,
    graph_c, graph_c, graph_M, graph_r]
  field_simp

theorem graph_speed (x : ℝ × ℝ) (ht : slant z ((F ξ₀).n z) (i x) 1 ∈ Multi.common F) (ξ : Ω)
    (hq : 0 < (graph H hz ξ₀ i hi).Q x ξ)
    (hor : 0 < speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1 * (graph H hz ξ₀ i hi).r ξ) :
    (graph H hz ξ₀ i hi).d x ξ =
      speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1 := by
  have hd := ((graph H hz ξ₀ i hi).d_sq x ξ hq).trans (graph_square H hz ξ₀ i hi x ht ξ).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he|he
  · exact he
  have hpos : 0 < (graph H hz ξ₀ i hi).d x ξ * (graph H hz ξ₀ i hi).r ξ := by
    rw [Plane.d_apply, mul_right_comm, ← sq]
    exact mul_pos (sq_pos_of_ne_zero ((graph H hz ξ₀ i hi).ne ξ)) (Real.sqrt_pos.mpr hq)
  rw [he,neg_mul] at hpos
  exact False.elim (not_lt_of_ge (neg_nonpos.mpr hor.le) hpos)

theorem graph_raised (x v w : ℝ × ℝ) (ht : slant z ((F ξ₀).n z) (i x) 1 ∈ Multi.common F) (ξ : Ω)
    (hq : 0 < (graph H hz ξ₀ i hi).Q x ξ) :
    (graph H hz ξ₀ i hi).H x v w ξ = i v ((F ξ).up (slant z ((F ξ₀).n z) (i x) 1) (i w)) := by
  have ha := normal_adapted (hz ξ₀) rfl
  have hr := timeForm_ne (hz ξ₀) (hz ξ)
  have h₁ : ((graph H hz ξ₀ i hi).r ξ)^2 *
      ((graph H hz ξ₀ i hi).M v w ξ - (graph H hz ξ₀ i hi).c v ξ * (graph H hz ξ₀ i hi).c w ξ) =
      i v ((F ξ).up z (i w)) -
      i v (pull (F ξ₀) z ((F ξ).n z)) * i w (pull (F ξ₀) z ((F ξ).n z)) := by
    rw [graph_M,graph_c,graph_c,graph_r]
    field_simp
  let a := fun b => i b (pull (F ξ₀) z ((F ξ).n (slant z ((F ξ₀).n z) (i x) 1)))
  have h₂ : a v * a w =
      ((graph H hz ξ₀ i hi).r ξ)^2 *
      ((graph H hz ξ₀ i hi).B x v ξ * (graph H hz ξ₀ i hi).B x w ξ / (graph H hz ξ₀ i hi).Q x ξ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (slant_ne ha (ht ξ)))
    calc
      _ = (speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1 * a v) *
          (speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z) (timeForm (F ξ₀) z) (i x) 1 * a w) := by ring
      _ = (((graph H hz ξ₀ i hi).r ξ)^2 * (graph H hz ξ₀ i hi).B x v ξ) *
          (((graph H hz ξ₀ i hi).r ξ)^2 * (graph H hz ξ₀ i hi).B x w ξ) := by
        dsimp [a]
        rw [graph_product H hz ξ₀ i hi x v ht ξ,graph_product H hz ξ₀ i hi x w ht ξ]
      _ = _ := by
        rw [graph_square H hz ξ₀ i hi x ht ξ]
        field_simp
  rw [Plane.H,mul_add,h₁,← h₂,← mixed_pair ha (hz ξ) (ht ξ),sub_add_cancel]

#print axioms graph_square
#print axioms graph_speed
#print axioms graph_raised
end ADM.Slice.Signed
