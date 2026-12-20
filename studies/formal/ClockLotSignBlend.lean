import Formal.ClockLotSignDraw

/-!
Formal combinations of physically available bias functions are realized by lotteries at a sufficiently small common scale. Every ticket is conserving.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindStep (Pattern Signal)
open LotFrame (Game Ticket Reads Physical Test)
open LagMoment (Terms)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {d : I → Fin 3} {W : Mat Lab}
variable {G H : Game} {p t a u b : ℝ} {n m k i j : ℕ} {S T : Set ℝ}
variable {f g : ℝ → ℝ → ℝ}

inductive Blend : ℕ → (ℝ → ℝ → ℝ) → Prop
  | basic {I : Type} [Fintype I] {d : I → Fin 3} {f : ℝ → ℝ → ℝ} {n : ℕ}
      (c : Fintype.card I ≤ n) (u : Signal d f) : Blend n f
  | add {n : ℕ} {f g} (a : Blend n f) (b : Blend n g) : Blend n (fun t p => f t p + g t p)

theorem Blend.agree (h : Blend n f) (e : ∀ t p, f t p = g t p) : Blend n g :=
  (show f = g from funext fun t => funext (e t)) ▸ h

theorem Blend.raise (h : Blend n f) (b : n ≤ m) : Blend m f := by
  induction h with
  | basic a u => exact .basic (a.trans b) u
  | add _ _ l r => exact (l b).add (r b)

theorem Blend.smul (h : Blend n f) (z : ℝ) : Blend n (fun t p => z * f t p) := by
  induction h with
  | basic a u => exact .basic a (u.smul z)
  | add _ _ l r => exact (l.add r).agree (by intros;ring)

def Available (n : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∃ b > (0:ℝ), ∀ u : ℝ, |u| ≤ b → ∃ G : Game, G.cap n ∧ G.fits ∧
    ∀ t ∈ Set.Ioo (0:ℝ) π, ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ a W, Allowed (total clock) W →
    G.yes p t a W true = 1/2 + u*f t p ∧ G.yes p t a W false = 1/2 - u*f t p

theorem ticket (c : Fintype.card I ≤ n) (u : Signal d f) : Available n f := by
  obtain ⟨b,p,k⟩ := u
  refine ⟨b,p,fun v r => ?_⟩
  obtain ⟨M,m,w⟩ := k _ r
  let a : Ticket := ⟨⟨I,inferInstance,d⟩,M,m.1⟩
  refine ⟨LotFrame.single a,fun _ => c,fun _ => m,fun t h x e z W g => ?_⟩
  have q (b : Bool) : (LotFrame.single a).yes x t z W b = a.yes x t z W b := by
    simp [Game.yes,LotFrame.single]
  rw [q,q]
  exact w t h x e z W g

theorem build (b : Blend n f) : Available n f := by
  induction b with
  | basic c u => exact ticket c u
  | add _ _ x y =>
    obtain ⟨a,p,g⟩ := x
    obtain ⟨b,q,h⟩ := y
    refine ⟨min a b / 2,by positivity,fun u e => ?_⟩
    have w : |2*u| ≤ min a b := by rw [abs_mul,abs_of_pos two_pos];linarith
    obtain ⟨G,c,d,r⟩ := g _ (le_min_iff.mp w).1
    obtain ⟨H,i,j,s⟩ := h _ (le_min_iff.mp w).2
    refine ⟨mix G H,cap c i,fits d j,fun t z p o a W v => ?_⟩
    obtain ⟨k,l⟩ := r t z p o a W v
    obtain ⟨m,n⟩ := s t z p o a W v
    rw [yes,yes,k,l,m,n]
    constructor <;> ring

end ClockNetwork.LotSign
