import Formal.ClockOddLagSpectrum

/-!
Reflection symmetry about the mean produces one explicit phase correction for all real dates. It rules out any guaranteed direction signal, even on an irregular schedule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}

def Balanced (C : Model U) (x : X → ℂ) :=
  Symmetric (weight C x) (center (weight C x) C.F)

def correction (p f : X → ℝ) (t : ℝ) := (phase p f t)^2

theorem adjusted (h : Symmetric p (center p f)) (u v : ℝ) :
    wave p f (v-u) = conj (correction p f u) * correction p f v *
      wave p f (-v- -u) := by
  have e : phase p f (v-u) ^ 2 = conj (correction p f u) * correction p f v := by
    rw [increment,mul_pow,correction,correction,map_pow]
  rw [← e,show -v- -u = -(v-u) by ring,negative,centered_wave p f (v-u),map_mul,
    real h,pow_two,← mul_assoc _ (conj _),mul_assoc (phase p f (v-u)) _ (conj _),
    Complex.mul_conj,unit_phase,Complex.ofReal_one,mul_one]

omit [Fintype I] in
theorem compatible (h : Balanced C x) (d : I → ℝ) :
    Compatible (ShellSign.list C x d) (ShellSign.list C x (-d))
      (correction (weight C x) C.F ∘ d) := by
  constructor
  · intro i
    rw [Function.comp_apply,correction,map_pow,unit_phase,one_pow]
  intro i j
  rw [dates,dates]
  exact adjusted h _ _

theorem silent (h : Balanced C x) (e : dot x x = 1) (d : I → ℝ) :
    ¬ ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.detectable C e]
  exact RayFrame.excludes (RayFrame.align (compatible h d))

theorem no_detector (h : Balanced C x) (e : dot x x = 1) (d : I → ℝ) (t : ℝ)
    (M : Operator (I → X × X)) :
    ∃ W, ShellSign.Allowed (UnitaryClock.total C) W ∧
      ShellSign.outcome C x d (-d) M t W ≤ 1/2 :=
  ShellSign.obstruction e (silent h e d) t M

end ClockNetwork.OddLag
