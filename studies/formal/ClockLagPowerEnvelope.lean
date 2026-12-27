import Formal.ClockLagPowerChance

/-!
One comparison polynomial controls each lottery. Its magnitude is bounded on the entire physical domain and some shared physical frame does at most as well at each test point.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortRead (gain)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}

local instance (priority := 2100) : DecidableEq Lab := fun x y => Classical.propDecidable (x=y)
local instance (priority := 2600) : DecidableEq (I → Lab) := fun x y => Classical.propDecidable (x=y)

theorem minimum {A B : Bank L} (m : B ∈ LotFrame.hull L A) (r : Bank L →ₗ[ℝ] ℝ) :
    ∃ W, Allowed (total clock) W ∧ r (LotFrame.act L W A) ≤ r B := by
  have c := r.continuous_of_finiteDimensional
  obtain ⟨W,w,a⟩ := (OddFlip.compact clock).exists_isMinOn
    ⟨1,⟨UnitaryAverage.identity _,Commute.one_right _⟩⟩
    (c.comp (LotFrame.continuous L A)).continuousOn
  refine ⟨W,w,?_⟩
  let S := {D : Bank L | r (LotFrame.act L W A) ≤ r D}
  have u : IsClosed S := isClosed_le continuous_const c
  apply closure_minimal _ u m
  apply convexHull_min
  · rintro _ ⟨V,v,rfl⟩
    exact a v
  intro D d E e x y g k b
  change r (LotFrame.act L W A) ≤ r _ at d e ⊢
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have z := add_le_add (mul_le_mul_of_nonneg_left d g) (mul_le_mul_of_nonneg_left e k)
  rwa [← add_mul,b,one_mul] at z

def curve (f : ℝ → ℝ → ℝ) (p t : ℝ) := BlindCost.scale t * (skew p * f p (PortRead.gain t))

def Bounded (f : ℝ → ℝ → ℝ) := ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t, |curve f p t| ≤ 2

theorem envelope (h : G.cap n) :
    ∃ f, Terms (n-3) f ∧ Bounded f ∧ ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t,
      ∃ W, Allowed (total clock) W ∧ 4*(score G p t 0 W - 1/2) ≤ curve f p t := by
  obtain ⟨B,m,q⟩ := LotFrame.fixed G.pattern G.bank
  obtain ⟨f,w,y⟩ := BlindCost.reduce (LotFrame.form h q)
  have b (p : ℝ) (c : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
      curve f p t = 2 * LotFrame.contrast G p t B := by
    rw [curve,← y p c t,LotFrame.linear,LotFrame.signal q c]
  refine ⟨f,w,fun p c t => ?_,fun p c t => ?_⟩
  · obtain ⟨U,u,r⟩ := minimum m (LotFrame.contrast G p t)
    obtain ⟨V,v,s⟩ := minimum m (-LotFrame.contrast G p t)
    rw [LotFrame.orbitScore] at r
    rw [LinearMap.neg_apply,LinearMap.neg_apply,LotFrame.orbitScore] at s
    have a := (bounds G c (BlindFrame.inverse u) t 0).1
    have d := (bounds G c (BlindFrame.inverse v) t 0).2
    rw [b p c t,abs_le]
    unfold score at a d
    constructor <;> linarith
  obtain ⟨U,u,r⟩ := minimum m (LotFrame.contrast G p t)
  rw [LotFrame.orbitScore] at r
  refine ⟨Uᴴ,BlindFrame.inverse u,?_⟩
  rw [b p c t,score]
  linarith

end ClockNetwork.LagPower
