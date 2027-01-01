import GowdyVolumeRotorEntangle
import Mathlib.Analysis.Complex.RealDeriv

/-! # The best first-order product approximation

We vary both factors. The transverse error after matching all
tangent components consists of one tensor of two orthogonal
remainders.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem add_left (f g : Weyl.H) (x : E) :
    tensor (f+g) x = tensor f x + tensor g x := by
  apply Lp.ext
  filter_upwards [tensor_ae (f+g) x,Lp.coeFn_add f g,Lp.coeFn_add (tensor f x) (tensor g x),
    tensor_ae f x,tensor_ae g x] with k h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,Pi.add_apply,h₃,Pi.add_apply,h₄,h₅,add_smul]

private theorem add_right (f : Weyl.H) (x y : E) :
    tensor f (x+y) = tensor f x + tensor f y := by
  apply Lp.ext
  filter_upwards [tensor_ae f (x+y),Lp.coeFn_add (tensor f x) (tensor f y),
    tensor_ae f x,tensor_ae f y] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,h₃,h₄,smul_add]

private theorem sub_right (f : Weyl.H) (x y : E) :
    tensor f (x-y) = tensor f x - tensor f y := by
  apply Lp.ext
  filter_upwards [tensor_ae f (x-y),Lp.coeFn_sub (tensor f x) (tensor f y),
    tensor_ae f x,tensor_ae f y] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,h₃,h₄,smul_sub]

private theorem scale_left (f : Weyl.H) (x : E) (c : ℂ) :
    tensor (c • f) x = c • tensor f x := by
  apply Lp.ext
  filter_upwards [tensor_ae (c • f) x,Lp.coeFn_smul c f,Lp.coeFn_smul c (tensor f x),
    tensor_ae f x] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,h₃,Pi.smul_apply,h₄,smul_eq_mul,mul_smul]

private theorem scale_right (f : Weyl.H) (x : E) (c : ℂ) :
    tensor f (c • x) = c • tensor f x := by
  apply Lp.ext
  filter_upwards [tensor_ae f (c • x) ,Lp.coeFn_smul c (tensor f x),tensor_ae f x]
    with k h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃,smul_comm]

def phaseStep (a t : ℝ) : ℂ := -Complex.I * ((t:ℂ) - a)

theorem phaseStep_self (a : ℝ) : phaseStep a a = 0 := by simp [phaseStep]

theorem phaseStep_rate (a : ℝ) : HasDerivAt (phaseStep a) (-Complex.I) a := by
  refine (((hasDerivAt_id a).ofReal_comp.sub_const (a:ℂ)).const_mul (-Complex.I)).congr_deriv ?_
  simp

def tangent (a : ℝ) (f g : Weyl.H) (x y : E) (t : ℝ) :=
  tensor (f + phaseStep a t • g) (x + phaseStep a t • y)

theorem tangent_self (a : ℝ) (f g : Weyl.H) (x y : E) :
    tangent a f g x y a = tensor f x := by simp [tangent,phaseStep_self]

theorem tangent_product (a : ℝ) (f g : Weyl.H) (x y : E) (t : ℝ) :
    Product (tangent a f g x y t) := tensor_product _ _

theorem tangent_rate (a : ℝ) (f g : Weyl.H) (x y : E) :
    HasDerivAt (tangent a f g x y) ((-Complex.I) • (tensor f y + tensor g x)) a := by
  have he : tangent a f g x y = fun t => tensor f x +
      phaseStep a t • (tensor f y + tensor g x) + (phaseStep a t)^2 • tensor g y := by
    funext t
    rw [tangent,add_left,add_right,add_right,scale_left,scale_left,scale_right,scale_right,
      smul_add,smul_smul,sq]
    abel
  rw [he]
  have hd := phaseStep_rate a
  refine (((hasDerivAt_const a (tensor f x)).add
    (hd.smul_const (tensor f y + tensor g x))).add ((hd.pow 2).smul_const _)).congr_deriv ?_
  simp [phaseStep_self]

def part (x y : E) := ⟪x,y⟫_ℂ / ⟪x,x⟫_ℂ

theorem tangent_remainder (f g : Weyl.H) (x p q : E) :
    tensor f p + tensor g q -
      (tensor f (p + part f g • q) + tensor (part x q • reject f g) x) =
      tensor (reject f g) (reject x q) := by
  have he : tensor (reject f g) q = tensor g q - part f g • tensor f q := by
    rw [reject,tensor_sub,scale_left,part]
  change _ = tensor (reject f g) (q - part x q • x)
  rw [add_right,scale_right,scale_left,sub_right,scale_right,he]
  abel

variable [CompleteSpace E] (B : Model E) {f g : Weyl.H}

def approximation (a : ℝ) (f g : Weyl.H) (x : E) :=
  tangent a f (part x (B.C a x) • reject f g) x (B.P a x + part f g • B.C a x)

theorem approximation_rate (a : ℝ) (hfg : Reciprocal f g) (x : E) :
    HasDerivAt (fun t => (dynamics B).U a t (tensor f x) - approximation B a f g x t)
      ((-Complex.I) • tensor (reject f g) (reject x (B.C a x))) a := by
  unfold approximation
  refine ((tensor_rate B hfg x a).sub (tangent_rate a f _ x _)).congr_deriv ?_
  rw [← smul_sub,tangent_remainder]


#print axioms phaseStep
#print axioms phaseStep_self
#print axioms phaseStep_rate
#print axioms tangent
#print axioms tangent_self
#print axioms tangent_product
#print axioms tangent_rate
#print axioms part
#print axioms tangent_remainder
#print axioms approximation
#print axioms approximation_rate
end ADM.Gowdy.VolumeRotor
