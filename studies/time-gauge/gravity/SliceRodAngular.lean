import SliceRodBase

/-! # Physical circle averaging with an arbitrary normalized reference -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Rod
open Pair Quantum MeasureTheory
open scoped InnerProduct Real
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (turn)
open AntiWick.Infinite (neutral Space End component operator operator_inner operator_norm
  operator_selfAdjoint AllMode analyze law weak_integrable)
open AntiWick.Infinite.Packet (circle circle_continuous circle_bound turn_continuous)
variable {s c a h t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 420000
open NeutralPoint (value value_cont value_bounded pointFull_uniform mean mean_invariant
  evolved pathFull metric_turn point_eq_average)
open TorusSpace (R eval avg avg_one avg_translate translate eval_translate)
open AntiWick.Infinite (physical physical_selfAdjoint)
open AntiWick.Infinite.Packet (orbit orbit_bound orbit_continuous orbit_invariant)
open Plane (Arc Mean)
variable {i : I} {j : I} {c₀ r : ℝ}
local notation "J" => neutral.subtypeₗᵢ
variable (P : Origin) {f : Labels → ℝ} {C : ℝ}
open AntiWick.Infinite.Packet (turn_commute)
open ContinuousLinearMap

def around (j : I) (b : ℝ) (f : Labels → ℝ) (z : Labels) :=
  f (turn (AntiWick.Infinite.component j) b z)

theorem around_cont (j : I) (b : ℝ) (hf : Continuous f) :
    Continuous (around j b f) := by
  let g : Labels → Labels × ℝ := fun z => (z,b)
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hu := (turn_continuous j).comp hg
  have hk := hf.comp hu
  exact hk

theorem around_bound (j : I) (b : ℝ) (hb : ∀ z, |f z| ≤ C) :
    ∀ z, |around j b f z| ≤ C := fun _ => hb _
#print axioms around_cont
#print axioms around_bound

/-- The weight stays fixed while the point travels around a circle. -/
theorem Origin.angular (j : I) (hf : Continuous f) (hb : ∀ z, |f z| ≤ C) :
    Mean (fun b => P.weigh (around j b f) (around_cont j b hf) (around_bound j b hb))
      (P.weigh (circle j f) (circle_continuous j hf) (circle_bound j hb)) := by
  have hm : Measurable (fun p : Labels × ℝ =>
      P.p p.1 * f (turn (AntiWick.Infinite.component j) p.2 p.1)) :=
    ((P.cont.comp continuous_fst).mul (hf.comp (turn_continuous j))).measurable
  unfold Origin.weigh around
  refine Plane.quantize_arc (r:=fun b z =>
    P.p z * f (turn (AntiWick.Infinite.component j) b z)) (D:=P.price*C)
      (C:=P.price*C) (f:=fun z => P.p z * circle j f z) hm ?_
        (P.cont.mul (circle_continuous j hf)).measurable ?_ ?_
  · intro z
    simp only [circle,intervalIntegral.integral_of_le Real.two_pi_pos.le,integral_const_mul]
    ring

theorem Origin.weigh_congr {g : Labels → ℝ} {D : ℝ}
    {hf : Continuous f} {hg : Continuous g}
    {bf : ∀ z, |f z| ≤ C} {bg : ∀ z, |g z| ≤ D}
    (h : f = g) : P.weigh f hf bf = P.weigh g hg bg :=
  Plane.congr_op (by rw [h])

theorem Origin.unchanged (hi : ∀ j : I, AntiWick.Invariant
    (AntiWick.Infinite.component j) f) : P.score f = f := by
  have hi' (j : I) (b : ℝ) (z : Labels) :
      f (turn (AntiWick.Infinite.component j) b z) = f z := hi j b z
  funext z
  have he : P.score f z = orbit P.p z * f z := by
    simp only [Origin.score,orbit,circle,hi',
      intervalIntegral.integral_mul_const,← mul_assoc]
  rw [he,P.norm,one_mul]

theorem on_physical {F : ℝ → Op Space} {A : Op Space}
    (k : Mean F A) :
    Mean (fun t => compress J (F t)) (compress J A) := by
  intro u v
  simp only [compress_apply,adjoint_inner_right]
  exact k (J u) (J v)
#print axioms Origin.angular
#print axioms Origin.weigh_congr
#print axioms Origin.unchanged
#print axioms on_physical

end Rod

end ADM.Slice
