import Formal.ClockLagShapeAchieve

/-!
The minimum admissible lag exponent gives a matching upper bound, including arbitrary frame-dependent responses and a lottery redesigned at each scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

theorem low (d : Domain S U) (h : Least S U n m) (r : Terms (n-3) f) (b : ℝ) :
    ∃ p ∈ S, ∃ u ∈ U, skew p * LagPower.part (n-3) m f p (b*u) ≤ 0 := by
  obtain ⟨⟨g,w,_⟩,y⟩ := h
  cases m with
  | zero =>
    obtain ⟨p,v⟩ := d.sources
    obtain ⟨u,z⟩ := d.ratios
    exact ⟨p,v,u,z,by simp [LagPower.part]⟩
  | succ m =>
    by_contra! j
    have a := (cut r m).rescale b
    rw [Nat.sub_add_cancel w.width] at a
    exact y m (by omega) ⟨_,a,j⟩

theorem limit (d : Domain S U) (h : Least S U n m) (g : G.cap n) (s : Short t) :
    ∃ p ∈ S, ∃ z ∈ steps U t, ∃ W, Allowed (total clock) W ∧
      LagPower.score G p z 0 W ≤ 1/2 + LagPower.budget (n-3) * t^(2*m+3) := by
  obtain ⟨f,r,y,a⟩ := LagPower.envelope g
  obtain ⟨p,j,u,l,b⟩ := low d h r (PortRead.gain t)
  obtain ⟨v,q,k⟩ := point s (d.positive l)
  obtain ⟨W,c,z⟩ := a p (d.population j) (step t u)
  refine ⟨p,j,_,⟨u,l,rfl⟩,W,c,?_⟩
  rw [← k] at b
  have e := z.trans (LagPower.at_bad r y (d.population j) v b)
  have pos := (LagPower.positive (n-3)).le
  have o := e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.1.le q _) pos)
  have i := mul_nonneg pos (pow_nonneg s.1.le (2*m+3))
  linarith only [o,i]

def Rate (S U : Set ℝ) (n k : ℕ) :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ t, Short t →
    (∃ G : Game, G.cap n ∧ G.fits ∧ ∀ z ∈ steps U t, Guarantee G S z (c*t^k)) ∧
    (∀ G : Game, G.cap n → ∃ p ∈ S, ∃ z ∈ steps U t, ∃ W, Allowed (total clock) W ∧
      LagPower.score G p z 0 W ≤ 1/2+C*t^k)

theorem sharp (d : Domain S U) (h : Least S U n m) : Rate S U n (2*m+3) := by
  obtain ⟨c,p,v⟩ := achieve d h.1
  exact ⟨c,p,_,LagPower.positive (n-3),fun t s => ⟨v t s,fun _ g => limit d h g s⟩⟩

theorem test (d : Domain S U) (s : Short t) (r : LotFrame.Reads S (steps U t) n) :
    Test S U n (n-3) := by
  have v : steps U t ⊆ Set.Ioo (0:ℝ) π := by
    rintro _ ⟨u,e,rfl⟩
    exact (point s (d.positive e)).1.openStep
  obtain ⟨h,f,w,g⟩ := LotFrame.necessary d.population d.sources v (d.ratios.image _) r
  have a := (level w).rescale (PortRead.gain t)
  rw [Nat.sub_add_cancel h] at a
  refine ⟨_,a,fun p c u e => ?_⟩
  have j := g p c (step t u) ⟨u,e,rfl⟩
  rw [(point s (d.positive e)).2.2] at j
  exact j

theorem physical (d : Domain S U) (s : Short t) (h : Test S U n m) :
    LotFrame.Physical S (steps U t) n := by
  obtain ⟨_,y,v⟩ := achieve d h
  obtain ⟨G,g,w,q⟩ := v _ s
  refine ⟨G,g,w,fun p a z b x W u => ?_⟩
  obtain ⟨o,j⟩ := q z b p a x W u
  have r := mul_pos y (pow_pos s.1 (2*m+3))
  exact ⟨o.trans_lt (sub_lt_self _ r),(lt_add_of_pos_right _ r).trans_le j⟩

end ClockNetwork.LagShape
