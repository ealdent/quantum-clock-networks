import TorusSpacetimeFrame
import TorusSpacetimeAtlas

/-! # The signed normal frame really is a basis of the ADM line element -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


open TorusMetric Homogeneous
variable {s c : ℝ} {u : Atlas s c}

def frame (b : Gauge u) (d : State) (x : Point) : Axis → Tangent
  | none => eval x (leaf b d).U • axisTime b d x
  | some i => (0,axis i)

def coframe (b : Gauge u) (d : State) (x : Point) (v : Tangent) : Axis → ℝ
  | none => eval x (b.N d) * v.1
  | some i => Homogeneous.spatial b d x v i

theorem lapse_unit (b : Gauge u) (d : State) (x : Point) :
    eval x (b.N d) * eval x (leaf b d).U = 1 := by
  rw [← map_mul]
  exact (congrArg (eval x) (leaf b d).unit).trans (map_one _)

theorem space_expansion (v : Point) :
    (∑ i, v i • ((0,axis i) : Tangent)) = (0,v) := by
  ext i
  · simp [Prod.fst_sum]
  · simp [axis,sum_apply,Prod.snd_sum]

theorem resolve (b : Gauge u) (d : State) (x : Point) (v : Tangent) :
    (∑ i, coframe b d x v i • frame b d x i) = v := by
  have h := lapse_unit b d x
  simp only [Fintype.sum_option,coframe,frame,space_expansion,smul_smul]
  rw [mul_right_comm,h,one_mul,axisTime,spatial_eq]
  ext i
  · simp
  · simp only [Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring

theorem coframe_frame (b : Gauge u) (d : State) (x : Point) (i j : Axis) :
    coframe b d x (frame b d x i) j = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [coframe,frame,spatial_eq,axisTime,axis,lapse_unit]

theorem metric_components (b : Gauge u) (d : State) (x : Point) (i j : Axis) :
    Homogeneous.line b d x (frame b d x i) (frame b d x j) = eval x ((leaf b d).metric i j) := by
  cases i <;> cases j
  · rw [frame,map_smul,normal_pair]
    simp only [axisTime,Prod.smul_fst,smul_eq_mul,Leaf.metric,map_neg,map_one]
    have h := lapse_unit b d x
    linear_combination -(eval x (b.N d) * eval x (leaf b d).U + 1) * h
  · rw [symmetric]
    simp [frame,normal_pair,Leaf.metric]
  · simp [frame,normal_pair,Leaf.metric]
  · simp [frame,Homogeneous.line_eq,spatial_eq,axis,Leaf.metric,atPoint,Matrix.mulVec,dotProduct]
    rfl

#print axioms resolve
#print axioms coframe_frame
#print axioms metric_components

end ADM.Quantum.TorusAtlas.Spacetime
