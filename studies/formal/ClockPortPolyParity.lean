import Formal.ClockPortPolyDegree

/-!
A half-turn of the common origin negates each off-diagonal amplitude. In the two resulting products separate their sum and the amplitude-weighted difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}

def amplitude (p : ℝ) := Real.sqrt (1-p) * Real.sqrt p
def atSign (p : ℝ) (b : Bool) := if b then amplitude p else -amplitude p

def Entry (U : ℝ → Bool → ℂ) :=
  ∃ a b c : ℂ, ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ s,
    U p s = a + (p:ℂ)*b + (atSign p s:ℂ)*c

def plus (z : ℂ) (V : ℝ → Bool → ℂ) (p : ℝ) := (z * (V p true + V p false)).re
def minus (z : ℂ) (V : ℝ → Bool → ℂ) (p : ℝ) :=
  amplitude p * (z * (V p true - V p false)).re

def Pair (n : ℕ) (V : ℝ → Bool → ℂ) :=
  ∀ z, Degree n (plus z V) ∧ Degree (n+1) (minus z V)

theorem square (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1) :
    amplitude p ^ 2 = p*(1-p) := by
  rw [amplitude,mul_pow,Real.sq_sqrt (sub_nonneg.mpr h.2),Real.sq_sqrt h.1,mul_comm]

theorem even_step (p : ℝ)
    (e : ∀ s, U p s = a + (p:ℂ)*b + (atSign p s:ℂ)*c)
    (V : ℝ → Bool → ℂ) (z : ℂ) :
    plus z (fun p s => U p s * V p s) p =
      plus (z*a) V p + p * plus (z*b) V p + minus (z*c) V p := by
  have k : z * (U p true * V p true + U p false * V p false) =
      z*a * (V p true + V p false) + (p:ℂ)*(z*b*(V p true + V p false)) +
      (amplitude p:ℂ)*(z*c*(V p true - V p false)) := by
    simp only [e,atSign,if_true,Bool.false_eq_true,if_false,Complex.ofReal_neg]
    ring
  simp only [plus,minus,k,Complex.add_re,Complex.re_ofReal_mul]

theorem odd_step (p : ℝ) (h : p ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ s, U p s = a + (p:ℂ)*b + (atSign p s:ℂ)*c)
    (V : ℝ → Bool → ℂ) (z : ℂ) :
    minus z (fun p s => U p s * V p s) p =
      minus (z*a) V p + p * minus (z*b) V p + p*(1-p) * plus (z*c) V p := by
  have k : z * (U p true * V p true - U p false * V p false) =
      z*a * (V p true - V p false) + (p:ℂ)*(z*b*(V p true - V p false)) +
      (amplitude p:ℂ)*(z*c*(V p true + V p false)) := by
    simp only [e,atSign,if_true,Bool.false_eq_true,if_false,Complex.ofReal_neg]
    ring
  rw [← square p h]
  simp only [plus,minus,k,Complex.add_re,Complex.re_ofReal_mul]
  ring

end ClockNetwork.PortPoly
