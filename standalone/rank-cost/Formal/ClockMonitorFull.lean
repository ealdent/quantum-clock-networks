import Formal.ClockMonitorWeak

/-!
The common graph estimate survives both private pins,
the free banks, and any independent reference. No
assumption on the energy variance of the reference enters.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness
variable (f : Bool → ZMod d → ℝ) (b : ℝ) (k : close f b)
variable (A B : Family (ZMod d) X)
variable (L : Model d X Y) (G : Operator (X × X)) (free : L.free = Witness.joined G 0)
variable (φ ψ : Source d)
include free in
theorem full (u : Space d X → ℂ) :
    let J := Offset.joint L.A L.B φ ψ L.free L.a
    applyFace f X (J u) - J (applyFace f X u) =
      (L.a:ℂ) • part f L.A L.B u := by
  dsimp only
  have a (i : Bool) (α : Source d) : Commute (sourceTerm i α) (applyFace f X) :=
    Flag.separate_sources (hand f) (paint_sym _) i α
  rw [free]
  simp only [Offset.joint,Offset.law,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,part,LinearMap.sub_apply,Module.End.mul_apply,
    commute_apply _ _ (show Commute (applyFace f X) _ from Flag.free (hand f) G),
    commute_apply _ _ (a true φ),commute_apply _ _ (a false ψ),smul_add,smul_sub]
  abel

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem meter_lift :
    watch (meter f Y) X = joined (applyFace f X) 0 := by
  apply LinearMap.ext
  intro u
  funext t
  rw [left_op]
  rfl

theorem decompose :
    jointLaw L φ ψ =
      joined (Offset.joint L.A L.B φ ψ L.free L.a) 0 + joined 0 L.ref := by
  apply LinearMap.ext
  intro u
  funext t
  simp [jointLaw,joined]

include free in
theorem section_action (u : Lab d X Y → ℂ) (y : Y) :
    (fun x => defect L (watch (meter f Y) X) φ ψ u (x,y)) =
      (L.a:ℂ) • part f L.A L.B (fun x => u (x,y)) := by
  have e : Commute (joined (applyFace f X) 0) (joined 0 L.ref) :=
    lift_commute _ _ _ _ (Commute.zero_right _) (Commute.zero_left _)
  rw [← full f L G free φ ψ]
  funext x
  simp only [meter_lift,defect,decompose,LinearMap.sub_apply,Module.End.mul_apply,
    LinearMap.add_apply,map_add,commute_apply _ _ e,add_sub_add_right_eq_sub,
    Pi.sub_apply,Pi.add_apply,left_op]

theorem slice_mass (u : Lab d X Y → ℂ) :
    weight u = ∑ y, weight (fun x => u (x,y)) := by
  rw [weight,Fintype.sum_prod_type,sum_comm]
  rfl

include free k in
theorem sufficient : safe L (meter f Y) φ ψ b := by
  intro u
  rw [slice_mass,slice_mass u,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [section_action f L G free φ ψ]
  let v := fun x => u (x,y)
  have m (w : Space d X → ℂ) :
      weight ((L.a:ℂ) • w) = L.a^2 * weight w := by
    exact (weight_scale w (L.a:ℂ)).trans (by rw [Complex.normSq_ofReal,sq])
  rw [m,mul_pow,sq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (graph_bound f b k L.A L.B v) (sq_nonneg _)

end ClockNetwork.Monitor
