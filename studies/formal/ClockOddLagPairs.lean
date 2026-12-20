import Formal.ClockOddLagFilter

/-!
Define symmetry by total weight at opposite frequencies. This treats all degeneracies and zero weights together, without matching eigenvectors individually.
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

def mass (p f : X → ℝ) (a : ℝ) := ∑ i with f i=a, p i
def Symmetric (p f : X → ℝ) := ∀ a, mass p f a = mass p f (-a)

def radii (p f : X → ℝ) := active (fun i => p i * f i) (fun i => f i ^ 2)

theorem reduce (p f : X → ℝ) (k : ℕ) :
    moment p f (2*k+1) = moment (fun i => p i * f i) (fun i => f i ^ 2) k := by
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← pow_mul,pow_succ]
  ring

theorem pair (p f : X → ℝ) (a : ℝ) :
    (∑ i with f i^2 = a^2, p i * f i) = (mass p f a - mass p f (-a)) * a := by
  simp only [mass,sum_filter,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases n : a=0
  · simp [n]
    intro h
    simp [h]
  by_cases r : f i = a
  · rw [r,if_pos rfl,if_pos rfl,if_neg (by intro h; apply n; linarith),sub_zero]
  by_cases t : f i = -a
  · rw [if_neg r,if_pos t,t,neg_sq,if_pos rfl]
    ring
  rw [if_neg (mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨r,t⟩)),
    if_neg r,if_neg t,sub_zero,zero_mul]

theorem symmetric (h : ∀ k < (radii p f).card, moment p f (2*k+1) = 0) :
    Symmetric p f := by
  simp only [reduce,radii] at h
  intro a
  by_cases g : a=0
  · simp [g]
  have e := isolate h (a^2)
  rw [pair] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right g)

end ClockNetwork.OddLag
