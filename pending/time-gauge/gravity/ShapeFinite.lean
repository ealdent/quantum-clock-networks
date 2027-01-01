import ShapePath

/-! Endpoint theorems on any generated trajectory. The scalar and tensor
coordinates, material curves and an accumulated lapse are the input. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Set

def Trajectory (Z : ℝ → Q) (c : ℝ) (N : ℝ → R) (X : ℝ → Vec R) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, MovingAt Z c (N t) (X t) t

def Tracks (X : ℝ → Vec R) (x : ℝ → Point) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (-vector (X t) (x t)) t

def Accumulates (N : ℝ → R) (x : ℝ → Point) (a : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt a (eval (x t) (N t)) t

variable {Z : ℝ → Q} {c : ℝ} {N : ℝ → R} {X : ℝ → Vec R} {x : ℝ → Point} {a : ℝ → ℝ}

theorem same_ends {f : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f 0 t) :
    f 1 = f 0 := by
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  rw [sub_zero,div_one] at he
  exact sub_eq_zero.mp he.symm

theorem Trajectory.ratio (h : Trajectory Z c N X) (hx : Tracks X x) (ha : Accumulates N x a) :
    shapeRatio (Z 1) (x 1) = shapeRatio (Z 0) (x 0) * Real.exp (-4 * rate c * (a 1 - a 0)) := by
  have e := same_ends (f := fun t => shapeRatio (Z t) (x t) * Real.exp (4 * rate c * a t))
    fun t ht => (h t ht).conserved (hx t ht) (ha t ht)
  rw [show -4 * rate c * (a 1 - a 0) = 4 * rate c * a 0 - 4 * rate c * a 1 by ring,
    Real.exp_sub,← mul_div_assoc,eq_div_iff (Real.exp_pos _).ne']
  exact e

/-- If all final points are reached by material curves from the initial
slice, pointwise nondegeneracy propagates. It need only hold initially. -/
theorem Trajectory.transport (h : Trajectory Z c N X) (hc : c ≠ 0) (hz : Regular (Z 0))
    (flow : ∀ y : Point, ∃ x a, x 1 = y ∧ Tracks X x ∧ Accumulates N x a) :
    Regular (Z 1) ∧ ∀ x a, Tracks X x → Accumulates N x a →
      eval (x 1) (clock (rate c) (Z 1)) = eval (x 0) (clock (rate c) (Z 0)) + (a 1 - a 0) := by
  have hp (x : Point) := (ratio_positive _ _).mpr (hz x)
  have hf : Regular (Z 1) := by
    intro y
    obtain ⟨x,a,rfl,hx,ha⟩ := flow y
    rw [← ratio_positive,h.ratio hx ha]
    exact mul_pos (hp _) (Real.exp_pos _)
  refine ⟨hf,fun x a hx ha => ?_⟩
  rw [clock_ratio_log _ hf,clock_ratio_log _ hz,h.ratio hx ha,
    Real.log_mul (hp _).ne' (Real.exp_pos _).ne',Real.log_exp]
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  field_simp
  ring

theorem Trajectory.spatial (h : Trajectory Z c (fun _ => 0) X) (hc : c ≠ 0)
    (hz : Regular (Z 0)) (flow : ∀ y : Point, ∃ x, x 1 = y ∧ Tracks X x) :
    Regular (Z 1) ∧ ∀ x, Tracks X x →
      eval (x 1) (clock (rate c) (Z 1)) = eval (x 0) (clock (rate c) (Z 0)) := by
  have hzero (x : ℝ → Point) : Accumulates (fun _ => 0) x (fun _ => 0) := by
    intro t _
    rw [map_zero]
    exact hasDerivAt_const _ _
  have ht := h.transport hc hz (fun y => by
    obtain ⟨x,he,hx⟩ := flow y
    exact ⟨x,_,he,hx,hzero x⟩)
  exact ⟨ht.1,fun x hx => by simpa only [sub_self,add_zero] using ht.2 x _ hx (hzero x)⟩

#print axioms Trajectory.ratio
#print axioms Trajectory.transport
#print axioms Trajectory.spatial
end ADM.Quantum.ShapeTime
