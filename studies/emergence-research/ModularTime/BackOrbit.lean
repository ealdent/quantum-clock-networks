import ModularTime.BackAnalytic

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A : Detector H} {B : Detector K} {m : ℕ}

structure Orbit (A : Detector H) where
  U : ℝ → H ≃ₗᵢ[ℂ] H
  start : ∀ x, U 0 x = x
  add : ∀ s t x, U s (U t x)=U (s+t) x
  strong : ∀ x, Continuous (fun t => U t x)
  fixed : ∀ t, U t A.g = A.g
  covary : ∀ s t x, A.P (t+s) (U s x) = U s (A.P t x)

namespace Orbit

variable (T : Orbit A)

def motion : Motion H where
  U := fun t => (T.U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  zero := T.start
  law := T.add
  strong := T.strong

theorem run (s : ℝ) (w : Word) (x : H) :
    A.run (moved w s) (T.U s x) = T.U s (A.run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons t w ih =>
    change A.run (moved w s) (A.P (t+s) (T.U s x)) = T.U s (A.run w (A.P t x))
    rw [T.covary,ih]

include T in
theorem stationary : Fixed A.amp := by
  intro w s
  have hv := T.run s w A.g
  rw [T.fixed] at hv
  rw [Detector.amp,Detector.state,hv]
  exact (congrArg (fun z => ⟪z,T.U s (A.run w A.g)⟫_ℂ) (T.fixed s).symm).trans
    ((T.U s).inner_map_map _ _)

theorem form (t : ℝ) (x : H) : A.P t x = T.U t (A.P 0 (T.U (-t) x)) := by
  have h := T.covary t 0 (T.U (-t) x)
  rwa [zero_add,T.add,add_neg_cancel,T.start] at h

theorem together {v : ℝ → H} (hv : Continuous v) :
    Continuous (fun t => T.U t (v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have a : Tendsto (fun t => T.U t (v t - v s)) (𝓝 s) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [LinearIsometryEquiv.norm_map] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hv.tendsto s))
  have b := a.add ((T.strong (v s)).tendsto s)
  simp only [map_sub,sub_add_cancel,zero_add] at b
  exact b

include T in
theorem projected : Strong A := by
  intro x
  rw [show (fun t => A.P t x) = (fun t => T.U t (A.P 0 (T.U (-t) x))) from
    funext (fun t => T.form t x)]
  let L := (A.P 0).mkContinuous 1 (fun v => by simpa only [one_mul] using A.norm_le 0 v)
  exact T.together (L.continuous.comp ((T.strong x).comp continuous_neg))

include T in
theorem regular [FiniteDimensional ℂ H] (m : ℕ) : Regular A.amp m := by
  letI : FiniteDimensional ℝ H := Module.Finite.trans ℂ H
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  have ha (v : H) : AnalyticLine (fun t => T.U t v) := T.motion.analytic v
  apply detector_line
  intro x
  have he : (fun t => A.P t x) = (fun t => T.U t (A.P 0 (T.U (-t) x))) :=
    funext (fun t => T.form t x)
  rw [he]
  let L := (LinearMap.toContinuousLinearMap (A.P 0)).restrictScalars ℝ
  exact matrix_line (fun t => (T.U t).toLinearEquiv.toLinearMap) ha analyticOnNhd_id
    ((L.analyticOnNhd _).comp ((ha x).comp analyticOnNhd_id.neg (mapsTo_univ _ _))
      (mapsTo_univ _ _))

end Orbit

end ModularTime.ReturnTest

