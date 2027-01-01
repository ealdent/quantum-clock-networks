import TorusReversalSurvey

/-! # Duration and both epochs modulo reversal -/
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

/-- One error score for the two orientations, including the diagonal. -/
def folded (s c x t : ℝ) (q : Parameters) : ℝ :=
  min (penalty (q,(scale s c,x,t))) (penalty (q,(scale s (-c),x,t)))

theorem scale_neg (s c : ℝ) : scale s (-c) = -scale s c := by
  rw [scale,scale,div_neg,neg_mul]

theorem folded_duration (hc : c ≠ 0) (s x t : ℝ) (q : Parameters) :
    abs (|duration s q| - |(t-x)/(-c/4)|) ≤ exp s * folded s c x t q := by
  rw [folded,mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  apply le_min
  · have h := penalty_duration s (scale s c,x,t) q
    rw [(Edge.geometric hc s x t).1] at h
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans h
  · have h := penalty_duration s (scale s (-c),x,t) q
    rw [(Edge.geometric (neg_ne_zero.mpr hc) s x t).1,neg_neg] at h
    rw [neg_div,div_neg,abs_neg]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans h

theorem folded_elapsed (s c x t : ℝ) (q : Parameters) :
    |elapsed q - (t-x)| ≤ folded s c x t q :=
  le_min (le_max_left _ _) (le_max_left _ _)

def unsigned (q : Parameters) : Parameters := (|q.1|,q.2)

theorem folded_dist (s c x t : ℝ) (q : Parameters) (hη : 0 < η) (ht : η ≤ |t-x|) :
    η * dist (unsigned q) (|scale s c|,x,t) ≤ folded s c x t q := by
  have aux (b : ℝ) :
      η * dist (unsigned q) (|scale s b|,x,t) ≤ penalty (q,(scale s b,x,t)) := by
    apply le_trans _ (penalty_dist (p:=(scale s b,x,t)) ht)
    apply mul_le_mul_of_nonneg_left _ hη.le
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_le_max (by simpa only [Real.dist_eq,unsigned] using
      abs_abs_sub_abs_le_abs_sub q.1 (scale s b)) le_rfl
  refine le_min (aux _) ?_
  simpa only [scale_neg,abs_neg] using aux (-c)


variable (U : Universal) (w : Window u a) (w' : Window v a)
  (ρ : TorusQuantum.Width) (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)

include w w' hB hu in
theorem both (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        ∀ S : Finset (Survey.Result (level h)),
        (∀ o, penalty (U.estimate (level h) o,(scale s c,x,t)) < ε → o ∉ S) →
        ∀ R : Finset (Survey.Result (level h)),
        (∀ o, penalty (U.estimate (level h) o,(scale s (-c),x,t)) < ε → o ∉ R) →
        ev (travel β ρ w h x y t) (U.event (level h) S) < δ ∧
          ev (J (travel β ρ w h x y t)) (U.event (level h) R) < δ := by
  have hb' := hB.image J.continuous
  have hu' : ∀ y ∈ J '' B, ‖y‖ = 1 := by
    rintro _ ⟨y,hy,rfl⟩
    rw [J.norm_map,hu y hy]
  filter_upwards [U.consistent w ρ hB hu he hd,U.consistent w' ρ hb' hu' he hd]
    with h h₁ h₂ y hy β hβ x t hx ht S hs R hr
  rw [← travel_reverse β ρ w w']
  exact ⟨h₁ y hy β hβ x t hx ht S hs,h₂ _ (mem_image_of_mem _ hy) β hβ x t hx ht R hr⟩

include w w' hB hu in
theorem fair_consistent (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        ∀ S : Finset (Survey.Result (level h)),
        (∀ o, folded s c x t (U.estimate (level h) o) < ε → o ∉ S) →
        ev (travel β ρ w h x y t) (fair (U.event (level h) S)) < δ := by
  filter_upwards [both U w w' ρ hB hu he hd] with h hh y hy β hβ x t hx ht S hs
  obtain ⟨h₁,h₂⟩ := hh y hy β hβ x t hx ht S
    (fun o ho => hs o (lt_of_le_of_lt (min_le_left _ _) ho)) S
    (fun o ho => hs o (lt_of_le_of_lt (min_le_right _ _) ho))
  rw [fair_born]
  linarith

#print axioms both
#print axioms fair_consistent
#print axioms scale_neg
#print axioms folded_duration
#print axioms folded_elapsed
#print axioms folded_dist

end ADM.Quantum.Reversal
