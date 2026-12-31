import SliceAccuracyTests

/-! # Binary families with a common open patch and rescaled metric -/
noncomputable section
namespace ADM.Slice.Accuracy.Limit
open Pair Filter Cone Set
open Sample.Binary (coord cross)
open scoped Topology InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {f : Frame} {c : ℝ} {hc : 0 < c} {z : Jet}

/-- Constant homothety by a positive factor, with the same time orientation. -/
def scaled (f : Frame) {c : ℝ} (hc : 0 < c) : Frame where
  dom := f.dom
  isOpen := f.isOpen
  g p := c^2 • f.g p
  n j := c⁻¹ • f.n j
  up j := (c⁻¹)^2 • f.up j
  smooth := contDiffOn_const.smul f.smooth
  smoothUp := contDiffOn_const.smul f.smoothUp
  sym j hj v w := by simp only [ContinuousLinearMap.smul_apply,f.sym j hj v w]
  unit j hj := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,f.unit j hj,smul_eq_mul]
    field_simp
  orth j hj y := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,f.orth j hj,smul_zero]
  pos j hj y hy := by
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_pos (sq_pos_of_pos hc) (f.pos j hj y hy)
  raise j hj l y := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,f.raise j hj,smul_eq_mul]
    field_simp

def family (f : Frame) {c : ℝ} (hc : 0 < c) : Bool → Frame
  | false => f
  | true => scaled f hc

theorem common (f : Frame) {c : ℝ} (hc : 0 < c) :
    Multi.common (family f hc) = f.dom := by
  ext x
  exact ⟨fun h => h false, fun h i => by cases i <;> exact h⟩

theorem different (hc : 0 < c) (hne : c ≠ 1) (hz : z ∈ f.dom) :
    (family f hc false).n z ≠ (family f hc true).n z ∧
    (family f hc false).g z.1 ≠ (family f hc true).g z.1 := by
  have hu := f.unit z hz
  constructor
  · intro h
    change f.n z = c⁻¹ • f.n z at h
    have he := congrArg (f.g z.1 (f.n z)) h
    rw [map_smul,hu,smul_eq_mul] at he
    exact hne (inv_eq_one.mp (by linarith only [he] : c⁻¹ = 1))
  · intro h
    change f.g z.1 = c^2 • f.g z.1 at h
    have he := congrArg (fun g : V →L[ℝ] V →L[ℝ] ℝ => g (f.n z) (f.n z)) h
    simp only [ContinuousLinearMap.smul_apply,hu,smul_eq_mul] at he
    exact hne (by nlinarith only [hc,he])

theorem labels (hc : 0 < c) (hne : c ≠ 1) (hf : f.dom.Nonempty) :
    Function.Injective (Label (family f hc)) := by
  obtain ⟨z,hz⟩ := hf
  have h : Label (family f hc) false ≠ Label (family f hc) true :=
    fun e => (different hc hne hz).1 (congrFun e ⟨z,by rwa [common]⟩)
  intro i j he
  cases i <;> cases j
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

/-- The size and sign of the original raised reading before changing any metric. -/
def response (T : Test (family f hc)) : ℝ :=
  T.m (T.z.2 (f.up T.z (coord T.k)))

/-- Read the tangent vector by contracting the original metric with the
pushforward of a fixed vector. This uses no knowledge of c. -/
def calibrated (hc : 0 < c) (hz : z ∈ f.dom) (k : Fin 3) : Test (family f hc) :=
  ⟨z,by rwa [common],k,f.g z.1 (z.2 (1:X))⟩

@[simp] theorem response_calibrated (hc : 0 < c) (hz : z ∈ f.dom) (k : Fin 3) :
    response (calibrated hc hz k) = 1 := by
  change f.g z.1 (z.2 (1:X)) (z.2 (f.up z (coord k))) = 1
  rw [f.sym z hz,f.raise z hz]
  rfl

/-- A fully specified nonempty patch for the example. -/
theorem flat_nonempty : Sample.Binary.flat.dom.Nonempty :=
  ⟨jet (horizontal 0) 0,
    (Sample.Binary.flat_good 0 Sample.Binary.site).mem (by simp [Sample.Binary.site])⟩

#print axioms scaled
#print axioms different
#print axioms labels
#print axioms response_calibrated
#print axioms flat_nonempty
end ADM.Slice.Accuracy.Limit
