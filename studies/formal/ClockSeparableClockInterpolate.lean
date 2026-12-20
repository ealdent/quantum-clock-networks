import Formal.ClockSeparableClockDark

/-!
Absolute click rates and complex amplitudes interpolate
linearly. Phase alignment will allow the desired contrasts
to be read off from these linear combinations.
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
variable {modes : I → Bool → ℂ} {levels : I → ℝ}

theorem balanced_blend (p : Law w) (g : ∀ i, Flat (σ i)) : Flat (blend w σ) := by
  intro i
  simp only [blend,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  constructor
  · rw [sum_comm]
    simp only [← mul_sum,fun k => (g k i).1,← sum_mul,← Complex.ofReal_sum,
      p.2,Complex.ofReal_one,one_mul]
  rw [sum_comm]
  simp only [← mul_sum,fun k => (g k i).2,← sum_mul,← Complex.ofReal_sum,
    p.2,Complex.ofReal_one,one_mul]

theorem blend_fits (w : I → ℝ) (h : ∀ i, Fits r (σ i) (levels i) (modes i)) :
    Fits r (blend w σ) (∑ i, w i * levels i)
      (fun j => ∑ i, (w i:ℂ) * modes i j) := by
  intro j s
  rw [expected,wave,mul_sum,Complex.re_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [h i,wave,mul_left_comm _ (w i:ℂ),Complex.re_ofReal_mul]
  ring

theorem interpolate (p : Law w) (h : ∀ i, Build r (levels i) (modes i))
    (a : (∑ i, w i * levels i) = m)
    (g : ∀ j, (∑ i, (w i:ℂ) * modes i j) = z j) : Build r m z := by
  choose σ b u v l using h
  rw [← a,← funext g]
  exact ⟨blend w σ,blend_products p b,blend_masked w u,balanced_blend p v,blend_fits w l⟩

end ClockNetwork.SeparableClock
