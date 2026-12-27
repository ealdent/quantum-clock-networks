import Formal.ClockProgramSize

/-!
Remove the logarithmic loss from the finite decoding step. All
physical assumptions enter through Available. The two uniform
constants C and t must be independent of the program error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
variable {ν n m : ℕ} {δ : ℝ} {C η K : ℝ}

def Available (X : Type) [Fintype X] (ν t : ℕ) (C η : ℝ) : Prop :=
  ∀ m : ℕ, t ≤ m → 0 < m → ∃ (J : Type) (_ : Fintype J), Nonempty (Estimates X J ν m C η)

theorem spread (C : ℝ) : ∃ K : ℝ, 0 < K ∧ 16*C ≤ K^2 := by
  refine ⟨4 * Real.sqrt C + 1,by positivity,?_⟩
  nlinarith [Real.sqrt_nonneg C,show Real.sqrt C ^ 2 = max C 0 from Real.sq_sqrt',le_max_left C 0]

theorem no_exact (p : 0 < ν) {t : ℕ} (h : Available X ν t C 0) : False := by
  obtain ⟨K,k,b⟩ := spread C
  obtain ⟨m,l⟩ := exists_nat_gt
    (max (t:ℝ) ((2 * Fintype.card X + 1 : ℝ) * K))
  have mt : (t:ℝ) < m := (max_lt_iff.mp l).1
  have e : t < m := by exact_mod_cast mt
  have g := lt_of_le_of_lt t.zero_le e
  obtain ⟨J,_,⟨A⟩⟩ := h m e.le g
  have q := A.packed g k b (by norm_num)
  have v : (2 * Fintype.card X + 1 : ℝ) < m/K :=
    (lt_div_iff₀ k).mpr (max_lt_iff.mp l).2
  have f : (m:ℝ) / K ≤ (m/K : ℝ)^ν := le_self_pow₀ (by linarith) p.ne'
  linarith

theorem sharp (ν t : ℕ) (C : ℝ) :
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧
      ∀ (η : ℝ), 0 < η → η ≤ η₀ → ∀ (X : Type) [Fintype X],
        Available X ν t C η → c ≤ (Fintype.card X:ℝ) * (Real.sqrt η)^ν := by
  obtain ⟨K,k,b⟩ := spread C
  refine ⟨(1/64/K)^ν * (1/2), (1/32 / ((t:ℝ)+2))^2,by positivity,by positivity,?_⟩
  intro η g hi X f h
  have q := (le_div_iff₀ (by positivity : (0:ℝ) < t+2)).mp
    ((Real.sqrt_le_iff.mpr ⟨by positivity,hi⟩))
  obtain ⟨m,r,y,l,u⟩ := queries t g q
  obtain ⟨J,_,⟨A⟩⟩ := h m r y
  exact A.dimension y k b l u

end ClockNetwork.ProgramPacking
