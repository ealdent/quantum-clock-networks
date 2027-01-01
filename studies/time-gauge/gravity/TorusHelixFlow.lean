import TorusHelixRates

/-! # A common time interval for a family of exact screw solutions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

structure Trajectory (u : Atlas s c) (y₀ : Params) (ε : ℝ) (y : ℝ → Params) : Prop where
  pos : 0 < ε
  initial : y 0 = y₀
  prepared : ∀ t ∈ Ioo (-ε) ε, Prepared u (y t)
  ode : ∀ t ∈ Ioo (-ε) ε, HasDerivAt y (rhs u (y t)) t

open scoped NNReal
theorem family (u : Atlas s c) :
    ∃ (ε : ℝ) (_ : 0 < ε) (U : Set Params) (_ : IsOpen U) (_ : origin s ∈ U)
      (Φ : Params → ℝ → Params) (L : ℝ≥0),
      (∀ y ∈ U, Trajectory u y ε (Φ y)) ∧
      (∀ t ∈ Ioo (-ε) ε, LipschitzOnWith L (fun y => Φ y t) U) ∧
      ContinuousOn (Function.uncurry Φ) (U ×ˢ Ioo (-ε) ε) := by
  have hs := rhs_smooth (prepared_near u).self_of_nhds.ball
  obtain ⟨ε,hε,U,ho,hm,Φ,L,hi,hφ,hL,hc⟩ := LatticeChart.local_ode_family
    (hs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) (prepared_near u)
  exact ⟨ε,hε,U,ho,hm,Φ,L,fun y hy => ⟨hε,hi y hy,fun t ht => (hφ y hy t ht).2,
    fun t ht => (hφ y hy t ht).1⟩,hL,hc⟩

namespace Trajectory
variable {y₀ : Params} {ε t : ℝ} {y : ℝ → Params}
variable (h : Trajectory u y₀ ε y)
include h

theorem start : 0 ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr h.pos,h.pos⟩

theorem smooth : ContDiffOn ℝ ∞ y (Ioo (-ε) ε) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => (h.ode t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (h.ode t ht).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    refine ContDiffOn.congr (f := rhs u ∘ y) ?_ (fun t ht => (h.ode t ht).deriv)
    intro t ht
    exact (contDiffAt_infty.mp (rhs_smooth (h.prepared t ht).ball) n).comp_contDiffWithinAt t (ih t ht)

theorem time (ht : t ∈ Ioo (-ε) ε) : (y t).1 = y₀.1 + t := by
  have h₁ (x : ℝ) (hx : x ∈ Ioo (-ε) ε) : HasDerivAt (fun r => (y r).1) 1 x :=
    (ContinuousLinearMap.fst ℝ ℝ (Plane × Plane)).hasFDerivAt.comp_hasDerivAt x (h.ode x hx)
  exact isOpen_Ioo.eqOn_of_deriv_eq (g := fun r => y₀.1 + r) isPreconnected_Ioo
    (fun r hr => (h₁ r hr).differentiableAt.differentiableWithinAt)
    (fun r _ => ((hasDerivAt_id' r).const_add y₀.1).differentiableAt.differentiableWithinAt)
    (fun r hr => (h₁ r hr).deriv.trans ((hasDerivAt_id' r).const_add y₀.1).deriv.symm)
    h.start (by simp [h.initial]) ht

theorem full : Noether.HamiltonOn u (lift ∘ y) (Ioo (-ε) ε) := by
  intro r hr
  have hp := h.prepared r hr
  exact ⟨hp.ball,_,lift.hasFDerivAt.comp_hasDerivAt r (h.ode r hr),hp.rate⟩

theorem regular : ContDiffOn ℝ ∞ (lift ∘ y) (Ioo (-ε) ε) := lift.contDiff.comp_contDiffOn h.smooth

theorem spacetime (b : Gauge u) (ht : t ∈ Ioo (-ε) ε)
    (p : Point) (v w : Homogeneous.Tangent) :
    Spacetime.Geometry.ricci b (lift ∘ y) t p v w =
      3*c^2/16 * Homogeneous.line b (lift (y t)) p v w :=
  h.full.of_charge b isOpen_Ioo isPreconnected_Ioo h.regular h.start
    (charge_zero (h.prepared 0 h.start).ball) ht p v w

end Trajectory

#print axioms family
#print axioms Trajectory.full
#print axioms Trajectory.spacetime

end ADM.Quantum.TorusAtlas.Helix
