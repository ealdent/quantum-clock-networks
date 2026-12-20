import Formal.ClockOnsetAugment

/-!
The complex coordinates restore the gap equations. A real
indicator stores the total weight at a chosen time. After
compression it belongs to exactly one surviving label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum
open scoped ComplexConjugate
variable {G J A Y : Type} [Fintype A] [Fintype Y]
variable {ω : G → ℝ} {τ : J → ℝ} {time w : A → ℝ} {r u : Y → ℝ}
variable (m : ∑ i, u i • features ω τ (r i) = ∑ i, w i • features ω τ (time i))

include m
theorem moment (g : G) :
    ∑ i, (u i:ℂ) * rotation (ω g) (r i) = ∑ i, (w i:ℂ) * rotation (ω g) (time i) := by
  have e := congrFun (congrArg Prod.fst m) g
  simpa only [Prod.fst_sum,Prod.smul_fst,sum_apply,Pi.smul_apply,Complex.real_smul,
    features,FiniteDial.point] using e

theorem protect (d : Function.Injective r) (pos : ∀ i, 0 < w i)
    (j : J) (a : A) (v : time a = τ j) :
    ∃ k, r k = τ j ∧ w a ≤ u k := by
  have e := congrFun (congrArg Prod.snd m) j
  simp only [Prod.snd_sum,Prod.smul_snd,sum_apply,Pi.smul_apply,smul_eq_mul,features,
    mul_ite,mul_one,mul_zero] at e
  have z : w a ≤ ∑ i, if r i = τ j then u i else 0 := by
    rw [e]
    let b (i : A) := if time i = τ j then w i else 0
    have p (i : A) (_ : i ∈ univ) : 0 ≤ b i := by
      unfold b
      split
      · exact (pos i).le
      exact le_rfl
    simpa only [b,v,if_true] using single_le_sum p (mem_univ a)
  have k : ∃ i, r i = τ j := by
    by_contra! q
    simp only [if_neg (q _),sum_const_zero] at z
    exact (pos a).not_ge z
  obtain ⟨i,h⟩ := k
  rw [sum_eq_single_of_mem i (mem_univ _),if_pos h] at z
  · exact ⟨i,h,z⟩
  intro l _ g
  exact if_neg fun m => g (d (m.trans h.symm))

end ClockNetwork.Onset
