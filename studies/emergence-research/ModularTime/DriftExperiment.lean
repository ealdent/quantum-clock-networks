import ModularTime.DriftCopy

noncomputable section
namespace ModularTime.Drift
open ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Copy
variable {W : Copy V H} {U : ℝ → H →L[ℝ] H} {T : ℝ → V →L[ℝ] V}
variable {h a e : ℝ}

def span (h t : ℝ) := 1+|t|/h

/-- A pair of clock groups calibrated on an embedding. -/
structure Delay (W : Copy V H) (U : ℝ → H →L[ℝ] H) (T : ℝ → V →L[ℝ] V)
    (h a e : ℝ) : Prop where
  small : ∀ t, ‖T t‖ ≤ 1
  large : ∀ t, ‖U t‖ ≤ 1
  sum : ∀ s t, U (s+t) = U s*U t
  add : ∀ s t, T (s+t) = T s*T t
  time : 0 < h
  scale : 0 ≤ a
  size : a ≤ 1/8
  fast : ∀ s, 0 ≤ s → s ≤ h → ‖T s-1‖ ≤ 1/8
  leave : ∀ t, ‖W.out (U t) (T t)‖ ≤ span h t * a
  enter : ∀ t, ‖W.back (U t) (T t)‖ ≤ span h t * a
  symmetric : ∀ t, ‖W.C (U (-t))-T (-t)‖ = ‖W.C (U t)-T t‖
  data : ‖W.C (U h)-T h‖ ≤ e

namespace Delay
variable (D : W.Delay U T h a e)
include D

theorem local_out (s : ℝ) (u : 0 ≤ s) (v : s ≤ h) :
    ‖W.out (U s) (T s)‖ ≤ 2*a := by
  apply (D.leave s).trans
  apply mul_le_mul_of_nonneg_right _ D.scale
  rw [span,abs_of_nonneg u]
  linarith [(div_le_one D.time).mpr v]

theorem step : Step (fun x => W.C (U x)) T h (4*a^2) e where
  time := D.time
  defect := by positivity
  precision := (norm_nonneg _).trans D.data
  group := D.add
  bounded := D.small
  contract t := (W.bound _).trans (D.large t)
  measured := D.data
  small t u v := by
    have y := (W.coarse (U t) (T t)).trans (D.local_out t u v)
    have z := norm_add_le_of_le y (D.fast t u v)
    rw [sub_add_sub_cancel] at z
    linarith [D.fast t u v,D.size]
  product s t u v w := by
    rw [D.sum]
    have r := D.enter s
    rw [span,abs_of_nonneg u] at r
    apply (W.estimate (U s) (U t) (T s) (T t)).trans
    have z := mul_le_mul r (mul_le_mul_of_nonneg_left (D.local_out t v w)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity) ((norm_nonneg _).trans r)
    convert z using 1
    ring

end Delay
end Copy

end ModularTime.Drift
