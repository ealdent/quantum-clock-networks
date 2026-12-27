import Formal.ClockPairSpanGaps

/-!
All unmarked pairs have distinct positive grid gaps. Marked pairs have distinct centers and those centers lie strictly between the two endpoints.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PairSpan
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

variable {P Q : Fin d × Fin d} {x₀ x₁ x₂ x₃ : Fin d}


theorem many (d : ℕ) : d.choose 2 ≤ (pairs d).card := by
  have e : (univ.powersetCard 2 : Finset (Finset (Fin d))).card = d.choose 2 := by simp
  rw [← e]
  apply card_le_card_of_surjOn (fun p : Fin d × Fin d => ({p.1,p.2} : Finset (Fin d)))
  intro S h
  obtain ⟨i,j,b,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h).2
  rcases lt_or_gt_of_ne b with p|p
  · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩
  exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,p⟩,pair_comm _ _⟩

theorem marked (a : Weak A) : ((pairs d).filter (Marked A)).card ≤ d-2 := by
  apply le_trans _ (show (Icc (1:ℕ) (d-2)).card ≤ d-2 by rw [Nat.card_Icc];omega)
  apply card_le_card_of_injOn (fun p : Fin d × Fin d => p.1.val)
  · intro P p
    obtain ⟨e,i,t,_⟩ := mem_filter.mp p
    have g : P.1 < P.2 := (mem_filter.mp e).2
    apply mem_Icc.mpr
    change 1 ≤ P.1.val ∧ P.1.val ≤ d-2
    omega
  intro P p Q q e
  obtain ⟨c,v⟩ := mem_filter.mp p
  obtain ⟨b,u⟩ := mem_filter.mp q
  exact centers a c b v u (Fin.ext e)

theorem unmarked (a : Weak A) (h : StrictMono A) (p : 0 < D) (c : FiniteLadder.OnGrid A D)
    (y : ∀ i, A i ≤ ↑(d-1)) :
    ((pairs d).filter fun x => ¬Marked A x).card ≤ D*(d-1) := by
  choose v g using c
  have s (P : Fin d × Fin d) (b : P ∈ pairs d) : v P.1 < v P.2 := by
    have e := mul_lt_mul_of_pos_left (h (mem_filter.mp b).2) (by positivity : (0:ℝ) < D)
    rw [g,g] at e
    exact_mod_cast e
  apply le_trans _ (show (Icc (1:ℕ) (D*(d-1))).card ≤ D*(d-1) by rw [Nat.card_Icc];omega)
  apply card_le_card_of_injOn (fun P : Fin d × Fin d => v P.2 - v P.1)
  · intro P w
    have u := s P (mem_filter.mp w).1
    have b := mul_le_mul_of_nonneg_left (y P.2) (Nat.cast_nonneg (α:=ℝ) D)
    rw [g] at b
    have z : v P.2 ≤ D*(d-1) := by exact_mod_cast b
    apply mem_Icc.mpr
    change 1 ≤ v P.2 - v P.1 ∧ v P.2 - v P.1 ≤ D*(d-1)
    omega
  intro P u Q w t
  obtain ⟨b,x⟩ := mem_filter.mp u
  obtain ⟨l,z⟩ := mem_filter.mp w
  apply gaps a h.injective b l x z
  apply mul_left_cancel₀ (by positivity : (D:ℝ) ≠ 0)
  rw [gap,gap,mul_sub,mul_sub,g,g,g,g,← Nat.cast_sub (s P b).le,← Nat.cast_sub (s Q l).le]
  exact congrArg Nat.cast t

end ClockNetwork.PairSpan
