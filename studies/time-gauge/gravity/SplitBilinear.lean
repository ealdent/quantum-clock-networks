import SplitWeight
import SplitMoving
import ShiftedContact

/-! # Actual derivatives of a bilocal integral

For I(e,a,b) = ∫ a(x)b(x+e) the two first derivatives transfer the
opposite factor to the weight of the local Euler map. Differentiating
again gives two frozen local Hessians and two cross derivatives, the
latter on the graphs with offsets e and −e.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Contact
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

structure Family (B : Region J) where
  value : Point → B.Config → ℝ
  mom : Point → B.Config → Fields J
  hess : Point → B.Config → Module.End ℝ (Fields J)
  first : ∀ e z v, HasDerivAt (fun t => value e (B.move z v t)) (pairing (mom e z) v) 0
  second : ∀ e z v w, HasDerivAt (fun t => pairing (mom e (B.move z v t)) w)
    (pairing (hess e z v) w) 0
  symm : ∀ e z v w, pairing (hess e z v) w = pairing (hess e z w) v
  graph : ∀ e z, GraphContact e (hess e z)
  cont : ∀ z, Continuous (fun e => value e z)
  joint : ∀ z i, Continuous (fun p : Point × Point => eval p.2 (mom p.1 z i))

variable (z : B.Config) (a b : B.Form) (e : Point)

private def drag (e : Point) : Module.End ℝ R where
  toFun := translate e
  map_add' := translate_add e
  map_smul' := translate_smul e

def wing := B.weight z a (translate e (B.read z b))

def crossRate : Module.End ℝ (Fields J) :=
  (B.weight z a).comp ((drag e).comp (B.velocity z b))

def wingRate : Module.End ℝ (Fields J) :=
  B.hess z (B.constant (translate e (B.read z b)) * a) + B.crossRate z a b e

theorem cross_test (v w : Fields J) :
    pairing (B.crossRate z a b e v) w =
      avg (translate e (B.velocity z b v) * B.velocity z a w) :=
  B.weight_pair z a _ w

theorem wing_derivative (v w : Fields J) :
    HasDerivAt (fun t => pairing (B.wing (B.move z v t) a b e) w)
      (pairing (B.wingRate z a b e v) w) 0 := by
  simp only [wing, weight_pair, wingRate, LinearMap.add_apply, map_add, cross_test,
    frozen_hessian]
  have d := (((B.jet z b v).translate e).mul (B.jet z (B.linearChange w a) v)).base.average
  simp only [B.read_change, B.start, map_add] at d
  rw [add_comm]
  exact d

theorem wing_contact (d : Point) (he : Offset d e) : GraphContact d (B.wingRate z a b e) := by
  apply GraphContact.add (.diagonal (B.hess_local _ _))
  apply GraphContact.one he
  intro s
  have h : Local (mult s) (mult (translate e s)) (drag e) :=
    Local.commutes (LinearMap.ext fun r => translate_mul e s r)
  exact (B.weight_local z a _).comp (h.comp (B.velocity_local z b s))

theorem weight_moving {r : Point → R} (hr : Moving r) (i : J) :
    Moving (fun t => B.weight z a (r t) i) := by
  have h (j : J) := Density.adj_moving z.val (B.expr a) j
    (w := fun t => Density.coeff (r t)) hr
  simp_rw [weight_formula]
  exact ((h i).add (h (B.flip i))).smul (2:ℝ)⁻¹

theorem wing_symm (v w : Fields J) :
    pairing ((B.wingRate z a b e + B.wingRate z b a (-e)) v) w =
      pairing ((B.wingRate z a b e + B.wingRate z b a (-e)) w) v := by
  have d (r s : R) : avg (translate e r * s) = avg (translate (-e) s * r) := by
    rw [mul_comm, avg_move]
  simp only [wingRate, LinearMap.add_apply, map_add, cross_test, d, B.symmetric z _ v w]
  ring

def bilocal (a b : B.Form) : Family B where
  value d y := avg (B.read y a * translate d (B.read y b))
  mom d y := B.wing y a b d + B.wing y b a (-d)
  hess d y := B.wingRate y a b d + B.wingRate y b a (-d)
  first d y v := by
    have r := ((B.jet y a v).mul ((B.jet y b v).translate d)).base.average
    simp only [B.start, map_add] at r
    rw [map_add, LinearMap.add_apply, wing, wing, weight_pair, weight_pair]
    rw [mul_comm (translate d _), ← avg_move]
    exact r
  second d y v w := by
    simp only [map_add, LinearMap.add_apply]
    exact (B.wing_derivative y a b d v w).add (B.wing_derivative y b a (-d) v w)
  symm d y v w := B.wing_symm y a b d v w
  graph d y := (B.wing_contact y a b d d (.inr (.inl rfl))).add
    (B.wing_contact y b a (-d) d (.inr (.inr rfl)))
  cont y := continuous_avg _ ((Moving.const (B.read y a)).mul (.right (B.read y b))).joint
  joint y i := ((B.weight_moving y a (.right (B.read y b)) i).add
    (B.weight_moving y b (.left (B.read y a)) i)).joint

def localFamily (a : B.Form) : Family B where
  value _ y := avg (B.read y a)
  mom _ y := B.mom y a
  hess _ y := B.hess y a
  first _ y := B.first_var y a
  second _ y := B.second_var y a
  symm _ y := B.symmetric y a
  graph _ y := GraphContact.diagonal (B.hess_local y a)
  cont _ := continuous_const
  joint y i := (Moving.const (B.mom y a i)).joint

#print axioms wing_contact
#print axioms weight_moving
#print axioms wing_derivative
#print axioms wing_symm
#print axioms bilocal
#print axioms localFamily
end Wheeler.Region
