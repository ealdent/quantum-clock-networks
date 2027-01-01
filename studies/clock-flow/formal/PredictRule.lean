import ClockFlow.PredictAngle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

/-! Predictions are specified separately for every operation.
No compatibility between their labels is assumed. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L G : Type*} [Group G] {α : ℝ} {x y : E} {i j : L}

structure Readings (L E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  zone : L → E → Prop
  nonempty : ∀ i, ∃ x, zone i x
  unit : ∀ {i x}, zone i x → ‖x‖=1
  orth : ∀ {i j x y}, i≠j → zone i x → zone j y → inner ℝ x y=0

structure Devices (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  apply : G → E → E
  one : ∀ x, apply 1 x=x
  product : ∀ g h x, apply (g*h) x = apply g (apply h x)
  preserves : ∀ g x y, inner ℝ (apply g x) (apply g y) = inner ℝ x y

variable {R : Readings L E} {D : Devices G E} {f : G → L → L}

def accurate (D : Devices G E) (R : Readings L E) (α : ℝ) (f : G → L → L) :=
  ∀ g ⦃i x⦄, R.zone i x → ∃ y, R.zone (f g i) y ∧ α < inner ℝ (D.apply g x) y

theorem Devices.is_unit (D : Devices G E) (g : G) (h : ‖x‖=1) : ‖D.apply g x‖=1 := by
  have k := D.preserves g x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h] at k
  nlinarith [norm_nonneg (D.apply g x)]

theorem accurate.identity (a : accurate D R (√3/2) f) (i : L) : f 1 i=i := by
  obtain ⟨x,u⟩ := R.nonempty i
  obtain ⟨y,v,w⟩ := a 1 u
  by_contra e
  rw [D.one,R.orth (Ne.symm e) u v] at w
  exact (not_lt.mpr (by positivity)) w

theorem accurate.product (a : accurate D R (√3/2) f) (g h : G) (i : L) :
    f (g*h) i = f g (f h i) := by
  obtain ⟨x,u⟩ := R.nonempty i
  obtain ⟨y,v,w⟩ := a h u
  obtain ⟨z,p,q⟩ := a g v
  obtain ⟨r,s,t⟩ := a (g*h) u
  rw [D.product] at t
  have k := D.is_unit g (D.is_unit h (R.unit u))
  have b := D.is_unit g (R.unit v)
  by_contra e
  exact three_links k b (R.unit p) (R.unit s) (by rwa [D.preserves]) q t
    (R.orth (Ne.symm e) p s)

def action (a : accurate D R (√3/2) f) : G →* Equiv.Perm L where
  toFun g :=
    { toFun := f g, invFun := f g⁻¹
      left_inv := fun i => by rw [← a.product,inv_mul_cancel,a.identity]
      right_inv := fun i => by rw [← a.product,mul_inv_cancel,a.identity] }
  map_one' := Equiv.ext a.identity
  map_mul' g h := Equiv.ext (a.product g h)

theorem roots (a : accurate D R (√3/2) f) [Fintype L] (g : G)
    (p : ∃ h, h ^ (Fintype.card L).factorial = g) (i : L) : f g i=i := by
  classical
  obtain ⟨h,rfl⟩ := p
  have e : action a (h ^ (Fintype.card L).factorial) = 1 := by
    rw [map_pow,← Fintype.card_perm]
    exact pow_card_eq_one
  exact DFunLike.congr_fun e i

end ClockFlow.SharpPrediction
