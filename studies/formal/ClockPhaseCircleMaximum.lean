import Formal.ClockPhaseCircleAngle

/-!
Compare weighted absolute sines to any matching distribution whose first m−1 cosine moments vanish. The cumulative gap is monotone up to the limit at infinity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def deficit (w a : I → ℝ) (v b : J → ℝ) (t : ℝ) :=
  profile v b t - profile w a t

theorem growing (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    MonotoneOn (deficit w a v b) (Set.Ici 0) := by
  have h (t : ℝ) : HasDerivAt (deficit w a v b) (curve v b t - curve w a t) t :=
    (slope v b t).sub (slope w a t)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact sub_nonneg.mpr (at_scale p g e c (Set.mem_Ioi.mp hx).ne')

theorem sandwich (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (h : 0 ≤ t) :
    0 ≤ deficit w a v b t ∧
    deficit w a v b t ≤ score v b * (π/2) - score w a * (π/2) := by
  have k := growing p g e c
  constructor
  · have x := k (Set.left_mem_Ici (a:=0)) (Set.mem_Ici.mpr h) h
    rwa [show deficit w a v b 0 = 0 by simp [deficit,at_zero]] at x
  refine ge_of_tendsto ((endpoint v b).sub (endpoint w a)) ?_
  filter_upwards [eventually_ge_atTop t] with x hx
  exact k h (h.trans hx) hx

theorem bound (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    score w a ≤ score v b := by
  obtain ⟨i,j⟩ := sandwich p g e c (le_refl 0)
  exact le_of_mul_le_mul_right (sub_nonneg.mp (i.trans j)) (by positivity)

end ClockNetwork.PhaseCircle
