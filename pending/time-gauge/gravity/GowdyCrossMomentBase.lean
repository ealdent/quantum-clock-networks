import GowdyCrossADM
import GowdyArealMassBase

/-! # Mean and dilation coordinates of a nonlinear areal slice

Use two C²/C¹ data pairs d = (φ,p) and j = (ψ,M) in the original field
coordinates. The first pair after centering is (h,p′). The second pair
is (b,J), scaled in opposite directions by the mean m. -/

noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Real Cauchy
open OrbitFourier (mean)
open ArealMean (center center_deriv center_means totalP totalP_eq)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {ε L R T : ℝ} {d j : Data} {φ ψ γ : Field}

/-- Spatial mean of the first field. -/
def m (d : Data) := mean d.g

/-- Opposite rescalings preserve the second canonical pairing at fixed a. -/
def rescale (a : ℝ) (j : Data) : Data where
  g x := exp a * j.g x
  p x := exp (-a) * j.p x
  g2 := contDiff_const.mul j.g2
  p1 := contDiff_const.mul j.p1

/-- The pair (b,J). -/
def shape (d j : Data) := rescale (m d) j

/-- Spatial integral of the product of the second momentum and field. -/
def D (j : Data) := ∫ x in 0..2*π, j.p x * j.g x

/-- Canonical momentum conjugate to m at fixed h and b. -/
def P (d j : Data) := totalP d - D (shape d j)

theorem rescale_circle (a : ℝ) (hj : j.Circle) : (rescale a j).Circle :=
  ⟨fun x => congrArg (exp a * ·) (hj.1 x),fun x => congrArg (exp (-a) * ·) (hj.2 x)⟩

theorem split_circle (hd : d.Circle) (hj : j.Circle) :
    (center d).Circle ∧ (shape d j).Circle :=
  ⟨ArealMean.center_circle hd,rescale_circle _ hj⟩

theorem rescale_deriv (a : ℝ) (j : Data) (x : ℝ) :
    deriv (rescale a j).g x = exp a * deriv j.g x :=
  ((j.g2.differentiable (by norm_num) x).hasDerivAt.const_mul _).deriv

theorem rescale_cancel (a : ℝ) (j : Data) : rescale (-a) (rescale a j) = j := by
  apply Data.ext <;> intro x <;>
    simp only [rescale,neg_neg,← mul_assoc,← exp_add,neg_add_cancel,add_neg_cancel,exp_zero,one_mul]

theorem rescale_mul (a b c : ℝ) : exp (-a) * b * (exp a * c) = b * c := by
  rw [mul_mul_mul_comm,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem D_rescale (a : ℝ) (j : Data) : D (rescale a j) = D j :=
  intervalIntegral.integral_congr fun x _ => rescale_mul a (j.p x) (j.g x)

theorem D_shape (d j : Data) : D (shape d j) = D j := D_rescale (m d) j

theorem P_add_D (d j : Data) : P d j + D (shape d j) = totalP d := sub_add_cancel _ _

theorem P_eq (d j : Data) : P d j = ∫ x in 0..2*π, d.p x - j.p x * j.g x := by
  rw [P,D_shape,totalP,D,intervalIntegral.integral_sub
    (d.p1.continuous.intervalIntegrable _ _)
    ((j.p1.continuous.mul j.g2.continuous).intervalIntegrable _ _)]

theorem translation_split (hd : d.Circle) (j : Data) :
    Canonical.translation d j = Canonical.translation (center d) (shape d j) := by
  rw [Canonical.translation_eq,Canonical.translation_eq,ArealMean.momentum_split hd,shape]
  apply congrArg ((center d).momentum + ·)
  symm
  unfold Data.momentum
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [rescale_deriv]
  exact rescale_mul _ _ _

#print axioms m
#print axioms rescale
#print axioms shape
#print axioms D
#print axioms P
#print axioms rescale_circle
#print axioms split_circle
#print axioms rescale_deriv
#print axioms rescale_cancel
#print axioms rescale_mul
#print axioms D_rescale
#print axioms D_shape
#print axioms P_add_D
#print axioms P_eq
#print axioms translation_split

end ADM.Gowdy.Cross.Moment
