import SliceMultiBase
import SliceBinaryGenRatio
import SliceEinsteinMetric
import SliceDualBase

/-! # Horizontal jets, tilted jets and their conormals at a fixed event -/
noncomputable section
namespace ADM.Slice.Cone
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {y : V} {f g : Frame} {r t : ℝ} {l : Cov}

/-- The horizontal inclusion at a fixed event. -/
def base (y : V) : Jet :=
  (y, (0 : Cov).prod (ContinuousLinearMap.id ℝ X))

/-- Tilt only the tangent space, keeping the spacetime event fixed. -/
def tilt (y : V) (l : Cov) (t : ℝ) : Jet :=
  (y, (t • l).prod (ContinuousLinearMap.id ℝ X))

@[simp] theorem base_apply (y : V) (v : X) : (base y).2 v = (0,v) := rfl

@[simp] theorem tilt_apply (y : V) (l : Cov) (t : ℝ) (v : X) :
    (tilt y l t).2 v = (t * l v,v) := rfl

@[simp] theorem tilt_zero (y : V) (l : Cov) : tilt y l 0 = base y := by
  simp only [tilt, zero_smul, base]

theorem base_eq (t : ℝ) (x : X) : base (t,x) = jet (horizontal t) x := by
  refine Prod.ext ?_ ?_
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  exact (horizontal_space t x v).symm

theorem tilt_continuous (y : V) (l : Cov) : Continuous (tilt y l) := by
  have he : tilt y l = fun t : ℝ =>
      (y, (base y).2 + t • l.prod (0 : X →L[ℝ] X)) := by
    funext t
    refine Prod.ext ?_ ?_
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.prod_apply]
  rw [he]
  exact continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))

theorem mass_pos {f : Frame} {z : Jet} (hz : z ∈ f.dom) {l : Cov} (hl : l ≠ 0) :
    0 < l (f.up z l) := by
  have hn : f.up z l ≠ 0 := by
    intro he
    apply hl
    apply ContinuousLinearMap.ext
    intro v
    have hh := f.raise z hz l v
    rw [he, map_zero, map_zero, ContinuousLinearMap.zero_apply] at hh
    exact hh.symm
  rw [← f.raise z hz l (f.up z l)]
  exact f.pos z hz _ hn

/-- The common conormal, with temporal component one. -/
def beta (l : Cov) (t : ℝ) : V →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ X - t • l.comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem beta_apply (l : Cov) (t : ℝ) (v : V) :
    beta l t v = v.1 - t * l v.2 := rfl

@[simp] theorem beta_tilt (y : V) (l : Cov) (t : ℝ) (v : X) :
    beta l t ((tilt y l t).2 v) = 0 := by simp [beta_apply]

/-- Decompose in the first frame and contract with the common conormal.
This fixes the order and sign of the speed ratio. -/
theorem ratio_mul_beta (hf : tilt y l t ∈ f.dom) (g : Frame) :
    Sample.Binary.ratio f g (tilt y l t) * beta l t (f.n (tilt y l t)) =
      beta l t (g.n (tilt y l t)) := by
  have h := congrArg (beta l t) (f.split_formula hf (g.n (tilt y l t)))
  rw [map_add, map_smul, beta_tilt, add_zero, smul_eq_mul,
    f.sym _ hf (g.n _) (f.n _)] at h
  exact h.symm

#print axioms base_eq
#print axioms tilt_continuous
#print axioms mass_pos
#print axioms ratio_mul_beta
end ADM.Slice.Cone
