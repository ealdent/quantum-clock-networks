import Formal.ClockToneReadProduct

/-!
The product test has a strict sign for every permissible
error vector. It realizes the same tolerance as the
existence proof using a search over all origins.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}

theorem choose_sign {u c : ℝ} (b : |u| < angle x) (d : 0 < c) (f : Bool) :
    decide (0 < sin x * (c*sin (signed f x + u))) = f := by
  cases f
  · have m : |(-(-x+u) - x)| < angle x := by
      rw [show -(-x+u)-x = -u by ring,abs_neg]
      exact b
    have a := same_sign m
    rw [sin_neg] at a
    apply decide_eq_false
    change ¬ 0 < sin x * (c*sin (-x+u))
    linarith only [mul_pos d a]
  have a := same_sign (x:=x) (y:=x+u) (by rwa [add_sub_cancel_left])
  exact decide_eq_true (show 0 < sin x*(c*sin (x+u)) by linarith only [mul_pos d a])

theorem decide_direction (b : 0 < p) (d : 0 < q)
    (m : 0 < DualTone.radius p q β)
    (a : ∀ i, |w i - trace ((p:ℝ)/q) β t f i| ≤ sin (DualTone.radius p q β) / 3) :
    answer p q β w = f := by
  have h : 0 < (p:ℝ)/q := by positivity
  obtain ⟨ρ,u,r,g,l⟩ := approximate h (radius_range p d β) m a true
  obtain ⟨σ,v,s,j,k⟩ := approximate h (radius_range p d β) m a false
  unfold answer
  rw [combine l k,centered d p]
  exact choose_sign (residual b d g j) (by positivity) _

theorem algorithm (b : 0 < p) (d : 0 < q) (m : 0 < DualTone.radius p q β)
    (k : 0 < n) (t : ℝ) (f : Bool) :
    1-failure n (DualTone.radius p q β) ≤
      run (ask ((p:ℝ)/q)) (answer p q β) n (data ((p:ℝ)/q) β t f) f := by
  have e := DualTone.positive (radius_range _ d _) m
  have h := success (ask ((p:ℝ)/q)) (answer p q β) (admissible ((p:ℝ)/q) β t f) k
    (by positivity : 0 < sin (DualTone.radius p q β)/3) f
    (fun _ a => decide_direction b d m a) univ.toList 0 (by simp)
  apply le_trans _ h
  rw [length_toList,card_univ,show Fintype.card Index = 4 by decide]
  unfold DualTone.failure
  push_cast
  exact le_of_eq (by ring)

end ClockNetwork.ToneRead
