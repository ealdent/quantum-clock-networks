import LatticeQuotientField

/-!
At a nearest translate the residual annihilates every infinitesimal
translation of either point. No choice of gauge coefficients over time
is needed, including at points with nontrivial stabilizer.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

def squareGap (x y : Input S) (a : Point) : ℝ :=
  euclidean S (x - act a y) (x - act a y)

def Nearest (x y : Input S) (a : Point) : Prop :=
  ∀ b : Point, squareGap x y a ≤ squareGap x y b

theorem squareGap_nonneg (x y : Input S) (a : Point) : 0 ≤ squareGap x y a :=
  (sq_nonneg _).trans (euclidean_coercive _)

theorem squareGap_zero (x y : Input S) (a : Point) :
    squareGap x y a = 0 ↔ x = action a y := by
  rw [squareGap,euclidean_zero,sub_eq_zero,act_apply]

theorem squareGap_continuousAt {T : Type*} [TopologicalSpace T]
    {x y : T → Input S} {a : T → Point} {t : T}
    (hx : ContinuousAt x t) (hy : ContinuousAt y t) (ha : ContinuousAt a t) :
    ContinuousAt (fun r => squareGap (x r) (y r) (a r)) t := by
  have hu := (act_continuous (S:=S)).continuousAt.comp (ha.prodMk hy)
  simp only [Function.comp_def] at hu
  have h := hx.sub hu
  have h' := ((euclidean S).continuous.continuousAt.comp h).clm_apply h
  simpa only [Function.comp_def,squareGap] using h'

variable {x y : Input S} {a : Point}

theorem Nearest.both (h : Nearest x y a) (b d : Point) :
    squareGap x y a ≤ euclidean S (act b x - act d (act a y)) (act b x - act d (act a y)) := by
  rw [← euclidean_act (-b), map_sub, act_comp, neg_add_cancel, act_zero,
    act_comp, act_comp]
  exact h _

private theorem stationary {F : ℝ → Input S} {v : Input S}
    (hf : HasDerivAt F v 0)
    (hm : ∀ r, euclidean S (F 0) (F 0) ≤ euclidean S (F r) (F r)) :
    euclidean S (F 0) v = 0 := by
  have h : IsLocalMin (fun r => euclidean S (F r) (F r)) 0 := Eventually.of_forall hm
  exact (mul_eq_zero.mp (h.hasDerivAt_eq_zero (euclidean_derivative hf))).resolve_left
    (by norm_num)

theorem Nearest.left (h : Nearest x y a) (j : I) :
    euclidean S (x - act a y) (translationVelocity j x) = 0 := by
  have ht := stationary ((action_axis_hasDerivAt j x).sub_const (act a y)) (by
    intro r
    have e := h.both (r • axis j) 0
    rw [act_zero] at e
    simpa only [zero_smul, action_at_zero] using e)
  simpa only [zero_smul,action_at_zero] using ht

theorem Nearest.right (h : Nearest x y a) (j : I) :
    euclidean S (x - act a y) (translationVelocity j (act a y)) = 0 := by
  have ht := stationary ((action_axis_hasDerivAt j (act a y)).const_sub x) (by
    intro r
    have e := h.both 0 (r • axis j)
    rw [act_zero] at e
    simpa only [zero_smul,action_at_zero] using e)
  simpa only [zero_smul,action_at_zero,map_neg,neg_eq_zero] using ht

/-- The pointwise condition for an admissible tangent at unit clock speed. -/
def UnitTangent (u : Chart S s c) (x v : Input S) : Prop :=
  Inside s u.t x ∧ IsCharacteristic u.reducedLiouville x v ∧ v.1 = 1

theorem Nearest.cancel {u : Chart S s c} {v w : Input S}
    (h : Nearest x y a) (hx : UnitTangent u x v) (hy : UnitTangent u y w)
    (hi : Inside s u.t (act a y)) :
    euclidean S (x - act a y) (v - act a w) =
      euclidean S (x - act a y)
        (canonicalField (-4/c) u.H x - canonicalField (-4/c) u.H (act a y)) := by
  obtain ⟨p,hp⟩ := (u.characteristic_unit_iff hx.1 hx.2.2).mp hx.2.1
  obtain ⟨q,hq⟩ := (u.characteristic_unit_iff hy.1 hy.2.2).mp hy.2.1
  rw [hp,hq,u.field_act a hy.1 hi]
  rw [map_sub (euclidean S _), map_sub (euclidean S _)]
  simp only [map_add,map_sum,map_smul,act_velocity,h.left,h.right,smul_zero,
    Finset.sum_const_zero,add_zero]

#print axioms Nearest.cancel
end ADM.Quantum.LatticeChart
