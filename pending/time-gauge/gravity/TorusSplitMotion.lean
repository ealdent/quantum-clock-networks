import TorusSplitPatch

/-! # Converting the elliptic split to the ADM lapse and shift at physical scale -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Filter
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded)
open TorusMetric
open TorusModuli.Hamilton (motion)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1050000
variable {s c : ℝ} {d : State} (u : Atlas s c)

/-- The sign converts the TT correction into the gauge part of the input. -/
def splitLapse (c r : ℝ) (f : R) : R := (2/c * Real.exp (-(2*r))) • f

def splitShift (r : ℝ) (X : Vec R) : Vec R := (-Real.exp (-(2*r))) • X

theorem split_mean_zero (r : ℝ) (X : Vec R) (hm : ∀ i, avg (X i) = 0) (i : I) :
    avg (splitShift r X i) = 0 := by
  simp only [splitShift,Pi.smul_apply,map_smul,hm,smul_zero]

theorem split_lie_scale (a : ℝ) (X : Vec R) (q : Tensor R) :
    lie chart (a • X) q = a • lie chart X q := by
  funext i j
  simp only [lie,Pi.smul_apply,Derivation.map_smul,smul_mul_assoc,mul_smul_comm,smul_add,Finset.smul_sum]

theorem split_identity (hc : c ≠ 0) (r : ℝ) (h B A : Tensor R) (f : R) (X : Vec R) :
    A = TorusLapse.output h A (h + (-2/c:ℝ) • B) f X + Real.exp (2*r) •
      (splitLapse c r f • ((-c/2:ℝ) • (delta + h) + B) +
        lie chart (splitShift r X) (delta + h)) := by
  rw [TorusLapse.output_eq,splitLapse,splitShift,split_lie_scale,TorusLapse.lie_add]
  funext i j
  apply eval_ext
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_smul,Real.exp_neg]
  have he : Real.exp (2*r) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

theorem Atlas.split_motion (hd : Ball s u.t d) (A : Tensor R) (f : R) (X : Vec R) :
    A = TorusLapse.output (u.X d) A (u.splitZ (param s u.t (weaken d))) f X +
      motion (u.z d) (splitLapse c d.1 f) (splitShift d.1 X) (u.W d).P := by
  rw [Atlas.W,Atlas.z,rescaled_motion,u.metric,u.splitZ_at hd]
  exact split_identity u.branch _ _ _ _ _ _

theorem Atlas.split_family {Y : Mat State} {b : ℝ} (hb : 0 < b)
    (hy : Mcost Y b) (sy : ∀ y, Sym (Y y)) :
    ∃ (f : Family State) (X : State → Vec R) (T : Mat State),
      Bounded f X (96*b) ∧ Mcost T (290*b) ∧ (∀ y, Free (T y)) ∧
      ∀ d, Ball s u.t d →
        let y := param s u.t (weaken d)
        (∀ i, avg (splitShift d.1 (X y) i) = 0) ∧
        Y y = T y + motion (u.z d) (splitLapse c d.1 (f y)) (splitShift d.1 (X y)) (u.W d).P := by
  obtain ⟨f,X,T,hf,ht,ht',he⟩ := u.split_patch hb hy sy
  refine ⟨f,X,T,hf,ht,ht',fun d hd => ?_⟩
  let y := param s u.t (weaken d)
  refine ⟨split_mean_zero _ _ (hf.mean y),?_⟩
  rw [he]
  exact u.split_motion hd (Y y) (f y) (X y)

#print axioms split_identity
#print axioms Atlas.split_motion
#print axioms Atlas.split_family
end ADM.Quantum.TorusAtlas
