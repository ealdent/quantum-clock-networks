import Formal.ClockDensityExtract

/-!
Whatever the starting time, a sum of distinct characters reaches
at least the norm of any chosen coefficient on an explicit interval.
This is a finite average, with no asymptotic mean or exchange of limits.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

open FiniteDial

def lengthFor (ω : Y → ℝ) (i : Y) := length (offsets ω i) univ

theorem peak (h : Function.Injective ω) (c : Y → ℂ) (i : Y) (T : ℝ) :
    ∃ t ∈ Set.Icc T (T+lengthFor ω i), ‖c i‖ ≤ ‖wave ω c t‖ := by
  obtain ⟨A,k,⟨D⟩,_⟩ := compress (offsets ω i) (offset_ne i h)
  haveI : Nonempty A := by
    by_contra! f
    have g := D.total
    simp at g
  by_contra! d
  have b (j : A) : ‖(D.prob j:ℂ) * (wave ω c (T+D.time j) *
      rotation (-ω i) (T+D.time j))‖ < D.prob j*‖c i‖ := by
    have z := D.window j
    have q : T+D.time j ∈ Set.Icc T (T+lengthFor ω i) :=
      ⟨le_add_of_nonneg_right z.1,add_le_add_left z.2 T⟩
    rw [norm_mul,norm_mul,mod_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (D.positive j)]
    exact mul_lt_mul_of_pos_left (d _ q) (D.positive j)
  have v := (norm_sum_le univ _).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty (fun j _ => b j))
  rw [extract,← sum_mul,D.total,one_mul] at v
  exact lt_irrefl _ v

end ClockNetwork.Density
