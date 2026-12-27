import Formal.ClockPhaseCodeBuckets

/-!
An integer relation on the actual energies must hold on the
proposed surrogates. Then even repeated terms in the finite
density argument retain enough aggregate weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Storage Density
open scoped ComplexConjugate
variable {Y : Type} [Fintype Y] {ω ν : Y → ℝ}

def Compatible (ω ν : Y → ℝ) :=
  ∀ z : Y → ℤ, ∑ i, (z i:ℝ) * ω i = 0 → ∑ i, (z i:ℝ) * ν i = 0

theorem collisions (h : Compatible ω ν) (n : ℕ) : Respects (move ω n) (move ν n) := by
  intro i j q
  have p := h (fun k => ((i k).val:ℤ) - (j k).val)
  simp only [Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,sub_eq_zero] at p
  exact p q

theorem substantial (h : Respects ω ν) (c : Y → ℂ) (t : ℝ)
    (g : ‖Density.wave ν c t‖ = 1) {q : ℝ} (p : 0 ≤ q) (d : Fintype.card Y * q < 1) :
    ∃ x, q < ‖grouped ω c x‖ := by
  by_contra! l
  rw [← compile h] at g
  have b : (Fintype.card (Set.range ω):ℝ) ≤ Fintype.card Y := by
    exact_mod_cast Fintype.card_range_le ω
  apply d.not_ge
  calc
    (1:ℝ) = ‖Density.wave (lift ω ν) (grouped ω c) t‖ := g.symm
    _ ≤ ∑ i, ‖grouped ω c i * rotation (lift ω ν i) t‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Set.range ω, q := sum_le_sum fun i _ => by
        rw [norm_mul,mod_one,mul_one]
        exact l i
    _ = Fintype.card (Set.range ω) * q := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right b p

end ClockNetwork.PhaseCode
