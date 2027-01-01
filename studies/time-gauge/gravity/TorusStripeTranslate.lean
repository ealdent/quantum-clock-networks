import TorusStripeDetector
import LatticeChartTransport

/-! # No translated representative changes the curvature reading -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}


open LatticeChart (shifted shifted_delta)
variable {a : Point} {w : Q} {e : State}

private theorem sum_shift (a : Point) (f : I → R) :
    translate a (∑ i, f i) = ∑ i, translate a (f i) := by
  apply eval_ext; intro x
  simp only [eval_translate,map_sum]

private theorem act_shift (a : Point) (A B : Tensor R) :
    act (shifted a A) (shifted a B) = shifted a (act A B) := by
  funext i j
  simp only [act,shifted,sum_shift,translate_mul]

private theorem inv_shift (h : (g w).q = shifted a (g z).q) :
    (g w).b = shifted a (g z).b := by
  have he : act (shifted a (g z).b) (g w).q = delta := by
    rw [h,act_shift,(g z).inverse,shifted_delta]
  calc
    _ = act (act (shifted a (g z).b) (g w).q) (g w).b := by rw [he,delta_act]
    _ = _ := by rw [act_assoc,(g w).reverse,act_delta]

theorem mixed_shift (h : (g w).q = shifted a (g z).q) :
    mixedRicci w = shifted a (mixedRicci z) := by
  have hh : translate a (half R) = half R := rfl
  have hG (k i j : I) : (g w).G k i j = translate a ((g z).G k i j) := by
    change levi chart (g w).q (g w).b k i j = translate a (levi chart (g z).q (g z).b k i j)
    rw [h,inv_shift h]
    simp only [levi,firstKind,shifted,sum_shift,translate_mul,translate_sub,translate_add,
      hh,d_translate]
  have hr : ricci chart (g w).G = shifted a (ricci chart (g z).G) := by
    funext i j
    simp only [ricci,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
      dT,ADM.trace,diag,slice,act,jac,shifted,hG,sum_shift,translate_mul,translate_add,
      translate_sub,← d_translate]
  rw [mixedRicci,hr,inv_shift h,act_shift,mixedRicci]

theorem secondForm_shift (hq : u.q e = shifted a (u.q d))
    (hP : (u.W e).P = shifted a (u.W d).P) :
    secondForm u e = shifted a (secondForm u d) := by
  have hh : translate a (half R) = half R := rfl
  have hd (i j : I) : translate a (delta i j) = delta i j :=
    congrFun (congrFun (shifted_delta a) i) j
  rw [secondForm,secondForm,hq,hP,act_shift]
  funext i j
  simp only [diag,shifted,sum_shift,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,translate_mul,
    translate_sub,hh,hd]

theorem reading_shift (hq : u.q e = shifted a (u.q d))
    (hP : (u.W e).P = shifted a (u.W d).P) : reading u e = reading u d := by
  have hm := mixed_shift (z := u.z d) (w := u.z e) (a := a) hq
  have he : integrand u e = translate a (integrand u d) := by
    rw [integrand,hm,secondForm_shift hq hP,act_shift,integrand]
    simp only [diag,shifted,sum_shift,translate_smul]
  rw [reading,he,avg_translate,reading]

#print axioms reading_shift

end ADM.Quantum.TorusAtlas.Stripe
