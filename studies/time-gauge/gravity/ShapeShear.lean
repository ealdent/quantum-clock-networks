import ShapeSmooth
import ShearGeometryPull

/-! The complete shear subgroup really gives the assumed spatial
trajectory. This uses actual smooth pullbacks of all six metric entries. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Shear
open scoped ContDiff

def amplitude (p : Profile) : R :=
  ⟨fun y => p.g (y 2),p.smooth.comp (contDiff_apply ℝ ℝ (2:I)),by
    intro i y
    by_cases h : i = 2 <;> simp [axis,h,p.periodic _]⟩

def shearShift (p : Profile) : Vec R := fun i => if i = 0 then amplitude p else 0

theorem amplitude_eval (p : Profile) (y : Point) : eval y (amplitude p) = p.g (y 2) := rfl

theorem d_amplitude (p : Profile) (i : I) :
    chart.d i (amplitude p) = extra (shearRate p 1) i := by
  apply eval_ext
  intro y
  have h := hasDerivAt_axis i (amplitude p) y 0
  have hg := ((contDiff_infty_iff_deriv.mp p.smooth).1 (y 2)).hasDerivAt
  have k : HasDerivAt (fun t : ℝ => y 2 + t * axis i 2) (axis i 2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (axis i 2)).const_add (y 2)
  have hm := hg.comp_of_eq 0 k (by simp)
  rw [zero_smul,add_zero] at h
  rw [h.unique hm]
  by_cases hi : i = 2 <;> simp [axis,hi,extra,rate_eval]

theorem shear_dir (p : Profile) (a : R) :
    chart.dir (shearShift p) a = amplitude p * chart.d 0 a := by
  simp [Electric.Chart.dir,shearShift,ite_mul]

theorem shear_div (p : Profile) : chart.div (shearShift p) = 0 := by
  simp [Electric.Chart.div,Fin.sum_univ_three,shearShift,d_amplitude]

theorem lie_shear (p : Profile) (q : Tensor R) (i j : I) :
    lie chart (shearShift p) q i j = chart.dir (shearShift p) (q i j) +
      extra (shearRate p 1) i * q 0 j + extra (shearRate p 1) j * q i 0 := by
  simp only [lie,Electric.Chart.dir,Finset.sum_add_distrib]
  simp [Fin.sum_univ_three,shearShift,d_amplitude]
  ring

theorem move_jets (p : Profile) (a : R) :
    JetVariation (fun s => move p s a) (chart.dir (shearShift p) a) := by
  apply smooth_jets (F:=fun s => move p s a) ((smooth a).comp (flow_smooth p))
  intro y
  have d := hasDerivAt_axis 0 a y 0
  rw [zero_smul,add_zero] at d
  have hm := d.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const (p.g (y 2))) (by simp)
  rw [shear_dir,map_mul,amplitude_eval,mul_comm]
  simpa only [one_mul] using hm

theorem extra_jets (p : Profile) (i : I) :
    JetVariation (fun s => extra (shearRate p s) i) (extra (shearRate p 1) i) := by
  apply (JetVariation.line 0 _).congr
  filter_upwards with s
  rw [zero_add]
  apply eval_ext
  intro y
  by_cases hi : i = 2 <;> simp [extra,hi,rate_eval]

theorem tensor_jets (p : Profile) (q : Tensor R) (i j : I) :
    JetVariation (fun s => tensor p s q i j) (lie chart (shearShift p) q i j) := by
  have h := (((move_jets p (q i j)).add ((extra_jets p i).mul (move_jets p (q 0 j)))).add
    ((extra_jets p j).mul (move_jets p (q i 0)))).add
      (((extra_jets p i).mul (extra_jets p j)).mul (move_jets p (q 0 0)))
  have he (k : I) : extra (shearRate p 0) k = 0 := by simp [extra,rate_zero]
  simp only [he,move_zero,mul_zero,zero_mul,add_zero] at h
  rw [lie_shear]
  exact h

theorem shear_generated (p : Profile) (z : Q) (s c : ℝ) :
    MovingAt (fun t => pull p t z) c 0 (shearShift p) s := by
  have h : drift c 0 (pull p s z) = 0 := by
    rw [drift_eq,smul_zero,scale]
    funext j
    cases j <;> simp [pack]
  intro j
  rw [h,add_zero,tangent_X,project_pack _ (Symbol.v_sym _ _ _)]
  have e (t : ℝ) : pull p (s+t) z = pull p t (pull p s z) := by rw [pull_add,add_comm]
  simp only [e]
  rcases j with _ | ⟨i,j⟩
  · exact move_jets p (phi (pull p s z))
  · exact tensor_jets p (g (pull p s z)).q i j

#print axioms shear_generated
end ADM.Quantum.ShapeTime
