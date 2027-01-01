import TorusReversalFold

/-! # A sign-free clock on the two branches -/
noncomputable section
namespace ADM.Quantum.Reversal
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Osgood Osgood.Pair Osgood.Pair.Survey
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

open Edge (elapsed duration travel travel_unit)
open Sample (ev)
variable {v : Atlas s (-c)} {B : Set Hilbert} {δ p : ℝ} {F : End}

variable (U : Universal) (w : Window u a) (w' : Window v a)
  (ρ : TorusQuantum.Width) (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)

def risk (n : ℕ) (y : Hilbert) (R : Parameters → Prop) [DecidablePred R] : ℝ :=
  ev y (fair (U.event n (Finset.univ.filter fun o => R (U.estimate n o))))

include w w' hB hu in
theorem intervals (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        risk U (level h) (travel β ρ w h x y t)
          (fun q => ε ≤ |elapsed q - (t-x)| ∨
            ε ≤ abs (|duration s q| - |(t-x)/(-c/4)|)) < δ := by
  filter_upwards [fair_consistent U w w' ρ hB hu
    (lt_min he (div_pos he (Real.exp_pos s))) hd] with h hh y hy β hβ x t hx ht
  refine hh y hy β hβ x t hx ht _ ?_
  intro o ho hs
  have hl := (folded_elapsed _ _ _ _ _).trans_lt (lt_min_iff.mp ho).1
  have hr := (folded_duration u.branch _ _ _ _).trans_lt
    ((lt_div_iff₀' (Real.exp_pos s)).mp (lt_min_iff.mp ho).2)
  exact (Finset.mem_filter.mp hs).2.elim (not_le.mpr hl) (not_le.mpr hr)

include w w' hB hu in
theorem epochs (hη : 0 < η) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → η ≤ |t-x| →
        risk U (level h) (travel β ρ w h x y t)
          (fun q => ε ≤ dist (unsigned q) (|scale s c|,x,t)) < δ := by
  filter_upwards [fair_consistent U w w' ρ hB hu (mul_pos hη he) hd]
    with h hh y hy β hβ x t hx ht hxt
  refine hh y hy β hβ x t hx ht _ ?_
  intro o ho hs
  have hr := (folded_dist _ _ _ _ _ hη hxt).trans_lt ho
  exact not_le.mpr ((mul_lt_mul_iff_right₀ hη).mp hr) (Finset.mem_filter.mp hs).2

#print axioms intervals
#print axioms epochs

end ADM.Quantum.Reversal
