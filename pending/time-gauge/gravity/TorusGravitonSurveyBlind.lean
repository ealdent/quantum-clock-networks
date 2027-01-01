import TorusGravitonSurveyUniversal

/-! # A prior-independent single reading for any fixed state in the neutral Hilbert space -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}
open TorusAtlas.Clip.Boundary (particles)
open Sample (ev)
open Edge (travel travel_unit)
variable {K P : Set Parameters} {B : Set Hilbert} {δ : ℝ} {p : Parameters}
open Edge (elapsed duration)

namespace Universal
variable (U : Universal)

/-- One recorded tuple, one table, no prior search interval. -/
def risk (n : ℕ) (y : Hilbert) (R : Parameters → Prop) [DecidablePred R] : ℝ :=
  ev y (U.event n (Finset.univ.filter fun o => R (U.estimate n o)))


theorem consistent (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        ∀ S : Finset (Result (level h)),
        (∀ o, penalty (U.estimate (level h) o,(scale s c,x,t)) < ε → o ∉ S) →
        ev (travel β ρ w h x y t) (U.event (level h) S) < δ := by
  filter_upwards [U.protocol.uniform w ρ hB hu he hd] with h hh y hy β hβ x t hx ht
  exact hh y hy β hβ x t hx ht (Set.mem_univ _)

/-- This test requires no gap between launch and reading. The signed duration
and the log-scale interval are recovered simultaneously. -/
theorem durations (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        U.risk (level h) (travel β ρ w h x y t)
          (fun q => ε ≤ |elapsed q - (t-x)| ∨ ε ≤ |duration s q - (t-x)/(-c/4)|) < δ := by
  filter_upwards [U.consistent w ρ hB hu (lt_min he (div_pos he (Real.exp_pos s))) hd]
    with h hh y hy β hβ x t hx ht
  refine hh y hy β hβ x t hx ht _ ?_
  intro o ho hs
  let q := U.estimate (level h) o
  let p : Parameters := (scale s c,x,t)
  have hl : |elapsed q - (t-x)| < ε :=
    lt_of_le_of_lt (le_max_left _ _) (lt_min_iff.mp ho).1
  have ht' := (penalty_duration s p q).trans_lt
    ((lt_div_iff₀' (Real.exp_pos s)).mp (lt_min_iff.mp ho).2)
  rw [show duration s p = (t-x)/(-c/4) from (Edge.geometric u.branch s x t).1] at ht'
  exact (Finset.mem_filter.mp hs).2.elim (not_le.mpr hl) (not_le.mpr ht')

/-- The complete ordered triple, including the sign of the scale, is
uniformly recovered whenever the true duration is separated from zero. -/
theorem ordered (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hη : 0 < η) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → η ≤ |t-x| →
        U.risk (level h) (travel β ρ w h x y t)
          (fun q => ε ≤ dist q (scale s c,x,t)) < δ := by
  filter_upwards [U.consistent w ρ hB hu (mul_pos hη he) hd] with h hh y hy β hβ x t hx ht hxt
  refine hh y hy β hβ x t hx ht _ ?_
  intro o ho hs
  have hq := (penalty_dist (p:=(scale s c,x,t)) (q:=U.estimate (level h) o) hxt).trans_lt ho
  exact (not_le.mpr ((mul_lt_mul_iff_right₀ hη).mp hq)) (Finset.mem_filter.mp hs).2

#print axioms consistent
#print axioms durations
#print axioms ordered
end Universal

end ADM.Quantum.Osgood.Pair.Survey
