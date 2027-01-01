import TorusMovingBase
import TorusMovingGauge
import TorusMotionIdentityVector

/-! # Subtraction of the projected flux equation for arbitrary chart inputs -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology
open TorusStaticKin (reduce)
open TorusLapse (Cap)
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1150000

variable {s c ε m n : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {A B P X Y : Tensor R} {v : Vec R} {f : R}

namespace Div

theorem div_sub (A B : Tensor R) :
    divT chart (A - B) = divT chart A - divT chart B := by
  funext j
  simp only [divT,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]

theorem apply_sub_left (A B : Tensor R) (x : Vec R) :
    applyVec (A-B) x = applyVec A x - applyVec B x := by
  funext j
  simp only [applyVec,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem source_sub_left (P B X : Tensor R) :
    vectorSource (P-B) X = vectorSource P X - vectorSource B X := by
  funext j
  simp only [vectorSource,sub_pair,LatticeExact.center,map_sub,sub_smul,crossGrad,
    Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,smul_sub]
  abel

theorem source_sub_right (P X Y : Tensor R) :
    vectorSource P (X-Y) = vectorSource P X - vectorSource P Y := by
  funext j
  simp only [vectorSource,dT_sub,pair_sub,LatticeExact.center,map_sub,sub_smul,crossGrad,
    Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,smul_sub]
  abel

/-- The centered coordinate flux of the difference of the two metric fields. -/
def forcing (P X : Tensor R) :=
  vectorSource P X - (2:ℝ) • applyVec X (divT chart P)

theorem forcing_sub (P B X : Tensor R) :
    forcing (P-B) X = forcing P X - forcing B X := by
  rw [forcing,forcing,forcing,div_sub,apply_sub,source_sub_left,smul_sub]
  abel

theorem source_full (hd : Ball s u.t d) :
    vectorSource (u.P d) (g (u.core d)).q =
      (2:ℝ) • applyVec (g (u.core d)).q (divT chart (u.P d)) := by
  have de (i j k : I) : chart.d k ((g (u.core d)).q i j) = chart.d k ((waveQ d) i j) := by
    rw [split_metric hd,Pi.add_apply,Pi.add_apply,map_add,low_q_const hd,zero_add]
  have dv : divT chart (waveP u d) = divT chart (u.P d) := by
    funext j
    simp only [divT,waveP,Pi.sub_apply,map_sub,low_p_const hd,sub_zero]
  funext j
  have e := vector_source_eq hd j
  rw [dv] at e
  rw [Pi.smul_apply,show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul,← e]
  have dt : dT chart j (g (u.core d)).q = dT chart j (waveQ d) :=
    funext fun a => funext fun b => de a b j
  simp only [vectorSource,dt,crossGrad,de]

/-- The reference metric multiplies the divergence of the difference.
No derivative of B appears in the right hand data. -/
theorem balance (hd : Ball s u.t d) (hz : Ball s u.t z) :
    forcing (u.P d) (displacement d z) +
      vectorSource (momentum u d z) (g (u.core z)).q =
    (2:ℝ) • applyVec (g (u.core z)).q (divT chart (momentum u d z)) := by
  have hx : displacement d z = (g (u.core d)).q - (g (u.core z)).q := by
    rw [displacement_metric hd hz,add_sub_cancel_left]
  rw [forcing,hx,source_sub_right,momentum,source_sub_left,source_full hd,source_full hz,
    div_sub,apply_sub,apply_sub_left,smul_sub,smul_sub]
  abel

theorem solve (q : Q) {v w : Vec R} (h : v = (2:ℝ) • applyVec (g q).q w) :
    w = (1/2:ℝ) • applyVec (g q).b v := by
  have h₁ : applyVec (g q).b (applyVec (g q).q w) = w :=
    funext (sum_hit _ _ (g q).inverse w)
  have h₂ : (2:ℝ) • applyVec (g q).q w =
      applyVec (g q).q w + applyVec (g q).q w := by
    rw [show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
  rw [h,h₂,apply_add,h₁]
  module

theorem flat_eq (hd : Ball s u.t d) (hz : Ball s u.t z) :
    divT chart (momentum u d z) =
      (1/2:ℝ) • applyVec (g (u.core z)).b
        (forcing (u.P d) (displacement d z) + vectorSource (momentum u d z) (g (u.core z)).q) :=
  solve _ (balance hd hz)

#print axioms source_full
#print axioms balance
#print axioms flat_eq

end Div
end ADM.Quantum.Motion.Moving
