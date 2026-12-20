import Formal.ClockSeparableClockPhases

/-!
Changing any one random phase permutes the tickets. Every
nonzero matrix entry must be invariant under all four
permutations. This eliminates unwanted coherences exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

def twirl (a b : Site → ℂ) := density (uniform Key) (ticket a b)
def factor (h i j k l : Site) := mask h i * conj (mask h j) * conj (mask h k) * mask h l

theorem symmetric (a b : Site → ℂ) (h i j k l : Site) :
    twirl a b (i,j) (k,l) = factor h i j k l * twirl a b (i,j) (k,l) := by
  simp only [twirl,density,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    ray,Matrix.vecMulVec_apply,Pi.star_apply,show ∀ z : ℂ, star z = conj z from fun _ => rfl]
  conv_lhs => rw [← Equiv.sum_comp (rotateKey h)]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [ticket,Apparatus.product,left,right,modulated,map_mul,starRingEnd_self_apply,
    factor,uniform]
  ring

theorem fixed_factor (i j k l : Site) (e : ∀ h, factor h i j k l = 1) :
    (i = j ∧ k = l) ∨ (i = k ∧ j = l) := by
  have a : Complex.I ≠ 1 := by intro d;simpa using congrArg Complex.im d
  have b : (-Complex.I) ≠ 1 := by intro d;simpa using congrArg Complex.im d
  by_cases d : i=j
  · left
    refine ⟨d,?_⟩
    subst j
    by_contra g
    specialize e k
    by_cases p : k=i
    · subst i
      simp [factor,mask,g,b] at e
    simp [factor,mask,p,g,b] at e
  by_cases c : i=k
  · right
    refine ⟨c,?_⟩
    subst k
    by_contra g
    specialize e j
    simp [factor,mask,Ne.symm d,g,b] at e
  specialize e i
  by_cases y : i=l
  · subst l
    norm_num [factor,mask,d,c] at e
  simp [factor,mask,d,c,y,a] at e

theorem masked (a b : Site → ℂ) : Masked (twirl a b) := by
  intro i j k l h
  refine fixed_factor i j k l fun p => mul_right_cancel₀ h ?_
  rw [one_mul]
  exact (symmetric a b p i j k l).symm

end ClockNetwork.SeparableClock
