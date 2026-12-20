import Formal.ClockLampCutThreshold

/-!
Match the desired direct and reversed labels by introducing one
cut in the actual time rule. The correction lies on its early side.
All readings stay away from the cut, including corrective ones.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}

def group (R : Rule levels a A) (early : Bool) (θ : ℝ) (i : A) :=
  policy early θ (R.time i)

def Margin (R : Rule levels a A) (θ z d : ℝ) :=
  θ+d < z ∧ ∀ i, R.time i < z ∧ Clear θ d (R.time i)

theorem assign (R : Rule levels a A) (h : a ≠ 0) (g : A → Bool) (early : Bool)
    (z : ℝ) (m : 0 ≤ d) (v : 0 < δ) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a (A ⊕ Y)) (θ : ℝ),
      Matches R D δ ∧ Margin D θ z d ∧ ∀ k, group D early θ (.inl k) = g k := by
  let o := fun i => if g i = early then (1:ℕ) else 0
  have e : 0 < δ/1493 := by positivity
  obtain ⟨Y,y,D,q,b,j,w⟩ := schedule h (complete R) (reachable R) e o (z-2*d)
    (show 0 ≤ 2*d by positivity)
  let c : A ⊕ Y → Bool := Sum.elim g (fun _ => early)
  have l (i k : A ⊕ Y) (f : c i = early) (u : c k ≠ early) :
      D.time i + 2*d < D.time k := by
    cases k with
    | inl k =>
      cases i with
      | inl i =>
        change g i = early at f
        change g k ≠ early at u
        exact j i k (by simp [o,u,f])
      | inr i => exact w i k
    | inr k => exact (u rfl).elim
  obtain ⟨θ,p,r⟩ := LampCut.split D.time c early z d (fun i => by linarith [b i]) l
  refine ⟨Y,y,D,θ,⟨_,e,(small e).trans_lt (by linarith),q⟩,⟨p,fun i => ?_⟩,fun k => ?_⟩
  · refine ⟨by linarith [b i],?_⟩
    have x := r i
    unfold Clear
    split at x
    · exact .inl x
    exact .inr x
  have x := r (.inl k)
  simp only [c,Sum.elim_inl] at x
  unfold group policy
  split_ifs at x with s
  · rw [if_pos (by linarith)]
    exact s.symm
  rw [if_neg (by linarith)]
  revert s
  cases early <;> cases g k <;> decide

end ClockNetwork.LampCut
