import Formal.ClockRayBasisResult

/-!
The periodic example attains both size limits. Its forward and reverse lists need d+1 ports, and no set of fewer than d fixed reference labels can be extended one at a time to witness the discrepancy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}
open SignWindow
variable {d : ℕ}

theorem complete_period (h : FullPeriod.Requires U x d) : Direction U x (d+1) := by
  obtain ⟨M,p,e⟩ := h.2.2
  exact ⟨M,p,fun A u => (lt_add_of_pos_right _ (by positivity : 0 < (1/2:ℝ)^(d+2))).trans_le
    (e A u)⟩

theorem lower (h : FullPeriod.Requires U x d) (s : Finset (Fin (d+1)))
    (k : Beats (take (sectionOf (SignWindow.run U x) (d+1)) s)
      (take (sectionOf (SignWindow.run U.conjTranspose x) (d+1)) s)) :
    d+1 ≤ s.card := by
  have q := (h.1 s (fun i => i.val.val)).mp k
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_surjective _ q

theorem sharp (d : ℕ) (p : 2 ≤ d) :
    ∃ f g : Fin (d+1) → Fin d → ℂ,
      Normal f ∧ Normal g ∧ Mirror f g ∧ Beats f g ∧ rank f univ = d ∧
      (∀ t, Beats (take f t) (take g t) → d+1 ≤ t.card) ∧
      (∀ s : Finset (Fin (d+1)), (∃ i, Beats (take f (insert i s)) (take g (insert i s))) →
        d ≤ s.card) := by
  obtain ⟨U,x,u,e,h⟩ := FullPeriod.every_position d p
  have a := cut (SignWindow.clock u e) (d+1)
  have b := cut (opposite u e) (d+1)
  have k := complete_period h
  refine ⟨_,_,a,b,fun i j => SignWindow.mirror u e _ _,k,?_,lower h,?_⟩
  · obtain ⟨t,r,w⟩ := short a b k
    have m := lower h t w
    have f := dimension (sectionOf (SignWindow.run U x) (d+1)) univ
    rw [Fintype.card_fin] at f
    omega
  rintro s ⟨i,j⟩
  have q := (lower h _ j).trans (card_insert_le i s)
  omega

end ClockNetwork.RayBasis
