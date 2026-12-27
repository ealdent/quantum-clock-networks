import Formal.ClockOddPowerTriangle

/-!
A stationary pair admits a direction measurement on some real calendar exactly when its occupied energies are asymmetric about their mean. Every fixed positive ratio of two gaps then works at sufficiently small scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics
variable {A B : ℝ → ℂ} {b : ℝ}

theorem live (h : First p f k) : scale p f k ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h.nonzero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem nonreal (h : Signal m A a) (b : a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), A t ≠ conj (A t) := by
  filter_upwards [h.value.eventually_ne b] with t w
  intro r
  have j := congrArg Complex.im r
  rw [Complex.conj_im] at j
  exact w (by rw [show (A t).im=0 by linarith,zero_div])

theorem sufficiently_small (e : dot x x = 1) (h : ¬ Balanced C x) (r : 0 < u) (s : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates (three u v) t)
      (-(dates (three u v) t)) := by
  obtain ⟨k,w⟩ := OddLag.first.mp h
  have b := (OddLag.range w (OddLag.centered C.F (OddLag.normalized C e))).1
  have g := nonreal (triangle_limit e w u v)
    (mul_ne_zero (live w) (sub_ne_zero.mpr (strict b r s).ne))
  filter_upwards [g] with t j
  rw [ShellSign.products C e]
  refine ⟨turn,?_⟩
  rw [reverse]
  change cycle C x (three u v) turn t ≠ conj (cycle C x (three u v) turn t)
  rw [triple]
  exact j

theorem three_iff (C : Model U) (e : dot x x = 1) (r : 0 < u) (s : 0 < v) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ShellSign.Detectable C x (dates (three u v) t)
      (-(dates (three u v) t))) ↔ ¬ Balanced C x := by
  constructor
  · intro h g
    obtain ⟨t,j⟩ := h.exists
    exact OddLag.silent g e _ j
  exact fun h => sufficiently_small e h r s

theorem classification (C : Model U) (e : dot x x = 1) :
    (∃ (I : Type) (_ : Fintype I) (d : I → ℝ), ShellSign.Detectable C x d (-d)) ↔
      ¬ Balanced C x := by
  constructor
  · rintro ⟨I,_,d,r⟩ g
    exact OddLag.silent g e d r
  intro h
  obtain ⟨t,j⟩ := (sufficiently_small e h zero_lt_one zero_lt_one).exists
  exact ⟨Fin 3,inferInstance,_,j⟩

end ClockNetwork.OddPower
