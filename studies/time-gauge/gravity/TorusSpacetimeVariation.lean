import TorusSpacetimeBase

/-! # Genuine unit-normal derivatives, including the noncoordinate bracket -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


variable {f : Leaf}

/-- A scalar and its normal derivative, with the leaf at time zero.
All spatial derivatives of the defining formula can be differentiated. -/
def Normal (f : Leaf) (x : ℝ → R) (a : R) : Prop :=
  JetVariation x (f.N * a + chart.dir f.X (x 0))

namespace Normal
variable {x y : ℝ → R} {a b : R}

theorem at_point (h : Normal f x a) (p : Point) :
    HasDerivAt (fun t => eval p (x t)) (eval p (f.N * a + chart.dir f.X (x 0))) 0 :=
  JetVariation.base h |>.pointwise p

theorem unique (h : Normal f x a) (k : Normal f x b) : a = b := by
  have he : f.N*a + chart.dir f.X (x 0) = f.N*b + chart.dir f.X (x 0) :=
    eval_ext (fun p => (h.at_point p).unique (k.at_point p))
  have e := congrArg (fun t => f.U * (t - chart.dir f.X (x 0))) he
  simpa only [add_sub_cancel_right,f.cancel'] using e

theorem add (h : Normal f x a) (k : Normal f y b) :
    Normal f (fun t => x t + y t) (a+b) := by
  unfold Normal
  rw [Electric.Chart.dir_add,mul_add,add_add_add_comm]
  exact JetVariation.add h k

theorem sub (h : Normal f x a) (k : Normal f y b) :
    Normal f (fun t => x t - y t) (a-b) := by
  have he := JetVariation.sub h k
  unfold Normal
  rw [Electric.Chart.dir_sub,mul_sub,sub_add_sub_comm]
  exact he

theorem mul (h : Normal f x a) (k : Normal f y b) :
    Normal f (fun t => x t * y t) (a*y 0 + x 0*b) := by
  unfold Normal
  convert JetVariation.mul h k using 1
  rw [Electric.Chart.dir_mul]
  ring

theorem sum {v : I → ℝ → R} {a : I → R} (h : ∀ i, Normal f (v i) (a i)) :
    Normal f (fun t => ∑ i, v i t) (∑ i, a i) := by
  simp only [I,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem half_mul (h : Normal f x a) :
    Normal f (fun t => half R * x t) (half R*a) := by
  have k : Normal f (fun _ => half R) 0 := by
    unfold Normal
    rw [mul_zero,zero_add,show chart.dir f.X (half R) = 0 from dir_const _ _]
    exact JetVariation.const _
  simpa only [zero_mul,zero_add] using k.mul h

/-- The bracket [n,eᵢ] acts on x by aᵢ n + Jᵢᵏ eₖ.
This follows from differentiating the lapse and the shift functions. -/
theorem spatial (h : Normal f x a) (i : I) :
    Normal f (fun t => chart.d i (x t)) (chart.d i a + f.a i * a +
      ∑ k, f.J i k * chart.d k (x 0)) := by
  unfold Normal
  convert JetVariation.d h i using 1
  rw [map_add,Derivation.leibniz,d_dir]
  simp only [smul_eq_mul,mul_add,mul_sum,← mul_assoc,f.grad_lapse,f.grad_shift,jac]
  ring

end Normal

def Mat (f : Leaf) (x : ℝ → Tensor R) (a : Tensor R) : Prop :=
  ∀ i j, Normal f (fun t => x t i j) (a i j)

namespace Mat
variable {x y : ℝ → Tensor R} {a b : Tensor R} {r : ℝ → R} {v : R}

theorem add (h : Mat f x a) (k : Mat f y b) :
    Mat f (fun t => x t + y t) (a+b) := fun i j => (h i j).add (k i j)

theorem sub (h : Mat f x a) (k : Mat f y b) :
    Mat f (fun t => x t - y t) (a-b) := fun i j => (h i j).sub (k i j)

theorem scale (h : Mat f x a) (k : Normal f r v) :
    Mat f (fun t => r t • x t) (v • x 0 + r 0 • a) :=
  fun i j => k.mul (h i j)

theorem mul (h : Mat f x a) (k : Mat f y b) :
    Mat f (fun t => act (x t) (y t)) (act a (y 0) + act (x 0) b) := by
  intro i j
  simp only [act,Pi.add_apply,← sum_add_distrib]
  exact Normal.sum (fun l => (h i l).mul (k l j))

theorem tr (h : Mat f x a) : Normal f (fun t => diag (x t)) (diag a) :=
  Normal.sum (fun i => h i i)

theorem delta : Mat f (fun _ => ADM.delta) 0 := by
  intro i j
  change JetVariation (fun _ => ADM.delta i j) (f.N*0 + chart.dir f.X (ADM.delta i j))
  have he : chart.dir f.X (ADM.delta i j) = 0 := congrFun (congrFun (flow_delta f.X (C:=chart)) i) j
  rw [he,mul_zero,zero_add]
  exact JetVariation.const _

end Mat

#print axioms Normal.spatial
#print axioms Mat.mul

end ADM.Quantum.TorusAtlas.Spacetime
