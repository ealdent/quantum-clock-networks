import Formal.ClockLagShapeDegree

/-!
Uniform realization of a signed polynomial on scaled spacing ratios. The reader knows the scale but receives no information about the actual ratio.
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

def signal (m : ℕ) (f : ℝ → ℝ → ℝ) (t p u : ℝ) :=
  PortRead.factor (step t u) * PortRead.gain t^m * (skew p * f p u)

def Tuned (n m : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∃ b > (0:ℝ), ∀ t, Short t → ∀ c : ℝ, |c| ≤ b → ∃ G : Game, G.cap n ∧ G.fits ∧
    ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Ioc (0:ℝ) 1, ∀ z W, Allowed (total clock) W →
      G.yes p (step t u) z W true = 1/2 + c * signal m f t p u ∧
      G.yes p (step t u) z W false = 1/2 - c * signal m f t p u

theorem ticket (c : ℝ) (l : a ≤ e) (h : e ≤ 2*a) (w : 2*a+3 ≤ n) (v : e ≤ m) :
    Tuned n m (LagMoment.term c a e) := by
  have r : Terms (2*a) (LagMoment.term c a e) := .one c l h le_rfl
  obtain ⟨b,o,j⟩ := LotSign.build ((LotSign.realize r).raise w)
  refine ⟨b,o,fun t s d y => ?_⟩
  have z := (LagPower.cosine s).1
  have q : |d * PortRead.gain t ^ (m-e)| ≤ b := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg z.1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg d) (pow_le_one₀ z.1 z.2)).trans y
  obtain ⟨G,g,x,f⟩ := j _ q
  refine ⟨G,g,x,fun p i u k z W a => ?_⟩
  obtain ⟨r₁,r₂⟩ := f _ (point s k).1.openStep p i z W a
  have y : PortRead.gain t^m = PortRead.gain t^(m-e) * PortRead.gain t^e := by
    rw [← pow_add,Nat.sub_add_cancel v]
  simp only [r₁,r₂,signal,LagMoment.term,(point s k).2.2,mul_pow,y]
  constructor <;> ring

theorem realize (h : Level n m f) : Tuned n m f := by
  induction h with
  | one c a v w y => exact ticket c a v w y
  | add _ _ x y =>
    obtain ⟨a,p,g⟩ := x
    obtain ⟨b,q,h⟩ := y
    refine ⟨min a b/2,by positivity,fun t j c e => ?_⟩
    have w : |2*c| ≤ min a b := by rw [abs_mul,abs_of_pos two_pos];linarith
    obtain ⟨G,d,v,r⟩ := g t j _ (le_min_iff.mp w).1
    obtain ⟨H,i,k,s⟩ := h t j _ (le_min_iff.mp w).2
    refine ⟨LotSign.mix G H,LotSign.cap d i,LotSign.fits v k,fun z u f l α W m => ?_⟩
    obtain ⟨o,b⟩ := r z u f l α W m
    obtain ⟨x,y⟩ := s z u f l α W m
    rw [LotSign.yes,LotSign.yes,o,b,x,y]
    unfold signal
    constructor <;> ring

end ClockNetwork.LagShape
