import Formal.ClockRayFramePermutation

/-!
Orient the interference test towards the difference of the two permutation products. One shot guarantees an advantage of one quarter of the modulus, uniformly over the common frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def Fits (M : Operator (Y → X)) :=
  Effect M ∧ ∀ F : X → ℝ, Commute (Epoch.law (energy Y F)) (mat M)

def Beats (f g : Y → X → ℂ) :=
  ∃ M : Operator (Y → X), Fits M ∧
    ∀ U, BasisChange U → 1/2 < chance M f g U

theorem probability_eq (u : Normal f) (h : BasisChange U) (p : Equiv.Perm Y) (a : ℂ) :
    read (detector (shuffle X p) a) (view f U) =
      (1 + (a*loopValue p f).re)/2 := by
  rw [read,combine,prob_ray,answer,tensor_weight (still u h),overlap,invariant h]

theorem offset (u : Normal f) (v : Normal g) (h : BasisChange U)
    (p : Equiv.Perm Y) (a : ℂ) :
    chance (detector (shuffle X p) a) f g U =
      1/2 + (a*(loopValue p f - loopValue p g)).re/4 := by
  rw [chance,rate,probability_eq u h,probability_eq v h,mul_sub,Complex.sub_re]
  ring

theorem peak (n : a ≠ 0) : normalize (conj a) * a = (‖a‖:ℂ) := by
  have g : (‖a‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr n)
  rw [normalize,Complex.norm_conj,div_mul_eq_mul_div,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,div_eq_iff g,pow_two]

theorem advantage (u : Normal f) (v : Normal g) (e : loopValue p f ≠ loopValue p g) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      chance M f g U = 1/2 + ‖loopValue p f - loopValue p g‖/4 := by
  have n := sub_ne_zero.mpr e
  let a := normalize (conj (loopValue p f - loopValue p g))
  have one : Complex.normSq a = 1 := normalized (by
    intro z
    apply n
    simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) z)
  refine ⟨detector (shuffle X p) a,⟨legal (moves X p) one,fun F => conserving F p a⟩,?_⟩
  intro U h
  rw [offset u v h,peak n,Complex.ofReal_re]

theorem distinguishes (u : Normal f) (v : Normal g) (e : loopValue p f ≠ loopValue p g) :
    Beats f g := by
  obtain ⟨M,h,q⟩ := advantage u v e
  refine ⟨M,h,fun U k => ?_⟩
  rw [q U k]
  exact lt_add_of_pos_right _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (by norm_num))

end ClockNetwork.RayFrame
