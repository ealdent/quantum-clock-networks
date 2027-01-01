import TorusReversalClock

/-! # A universal directional test on the two branches -/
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

/-- The output predicts a positive Hubble rate iff the inferred scale is positive. -/
def goesUp (n : ℕ) (o : Survey.Result n) : Prop := 0 < (U.estimate n o).1

instance (n : ℕ) : DecidablePred (goesUp U n) :=
  fun o => inferInstanceAs (Decidable (0 < (U.estimate n o).1))

def direction (n : ℕ) : End :=
  U.event n (Finset.univ.filter (goesUp U n))

theorem direction_effect (n : ℕ) : Reference.Effect (direction U n) :=
  event_effect U n _

theorem closer {r : Parameters} {b : ℝ} (hη : 0 < η) (ht : η ≤ |t-x|)
    (hq : penalty (r,(b,x,t)) < η * ε) : |r.1 - b| < ε := by
  have hr := (penalty_dist (p:=(b,x,t)) (q:=r) ht).trans_lt hq
  have h := (mul_lt_mul_iff_right₀ hη).mp hr
  rw [Prod.dist_eq] at h
  simpa only [Real.dist_eq] using (lt_of_le_of_lt (le_max_left _ _) h)

private theorem direction_total (n : ℕ) (z : Hilbert) (hz : ‖z‖ = 1) :
    1 - ev z (direction U n) =
      ev z (U.event n (Finset.univ.filter (fun o => ¬goesUp U n o))) := by
  have hh := event_split U z (goesUp U n)
  rw [hz,one_pow] at hh
  have aux (a b : ℝ) (h : a+b=1) : 1-a=b := by linarith only [h]
  unfold direction
  exact aux _ _ hh

private theorem signs (n : ℕ) (hη : 0 < η) (hxt : η ≤ |t-x|) (s c : ℝ) :
    (∀ o, penalty (U.estimate n o,(scale s c,x,t)) < η * scale s c →
      o ∉ Finset.univ.filter (fun o => ¬goesUp U n o)) ∧
    (∀ o, penalty (U.estimate n o,(scale s (-c),x,t)) < η * scale s c →
      o ∉ Finset.univ.filter (goesUp U n)) := by
  have hs : ∀ o, penalty (U.estimate n o,(scale s c,x,t)) < η * scale s c →
      o ∉ Finset.univ.filter (fun o => ¬goesUp U n o) := by
    intro o ho hmem
    have hlt := (abs_lt.mp (closer hη hxt ho)).1
    apply (Finset.mem_filter.mp hmem).2
    change 0 < (U.estimate n o).1
    linarith only [hlt]
  have hr : ∀ o, penalty (U.estimate n o,(scale s (-c),x,t)) < η * scale s c →
      o ∉ Finset.univ.filter (goesUp U n) := by
    intro o ho hmem
    have hlt := (abs_lt.mp (closer hη hxt ho)).2
    rw [scale_neg] at hlt
    have hp : 0 < (U.estimate n o).1 := (Finset.mem_filter.mp hmem).2
    linarith only [hp,hlt]
  exact ⟨hs,hr⟩

include w w' hB hu in
theorem direction_errors (hk : 0 < scale s c) (hη : 0 < η) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → η ≤ |t-x| →
        let z := travel β ρ w h x y t
        1 - ev z (direction U (level h)) < δ ∧ ev (J z) (direction U (level h)) < δ := by
  filter_upwards [both U w w' ρ hB hu (mul_pos hη hk) hd]
    with h hh y hy β hβ x t hx ht hxt
  dsimp only
  apply And.intro
  · rw [direction_total U (Pair.level h) _ (travel_unit β ρ w h x t (hu y hy))]
    have hg := signs U (Pair.level h) hη hxt s c
    exact (hh y hy β hβ x t hx ht _ hg.1 _ hg.2).1
  · unfold direction
    have hg := signs U (Pair.level h) hη hxt s c
    exact (hh y hy β hβ x t hx ht _ hg.1 _ hg.2).2

#print axioms direction_effect
#print axioms closer
#print axioms direction_errors

end ADM.Quantum.Reversal
