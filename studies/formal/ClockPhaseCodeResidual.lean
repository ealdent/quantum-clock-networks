import Formal.ClockPhaseCodeRemainder

/-!
Compress just the residual mass while keeping the 28 protected
labels and their probabilities untouched. Normalize the residual
for convex compression and then restore its scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {A : Type} [Fintype A] (R : Rule (fun i : ↥(beats a) => i.val) 1 A)
variable {p : ℝ}

theorem compress {w u : A → ℝ} (h : ∀ i, 0 < w i) {m : ℝ} (l : 0 < m)
    (d : ∑ i, w i = m) (a : ℝ) :
    ∃ (Y : Type) (_ : Fintype Y) (s v : Y → ℝ),
      Fintype.card Y ≤ 745 ∧ Function.Injective s ∧ (∀ i, s i ∈ Set.range u) ∧
      (∀ i, 0 < v i) ∧ (∑ i, v i = m) ∧ ∀ g,
      ∑ i, (v i:ℂ) * rotation (gap a g) (s i) =
        ∑ i, (w i:ℂ) * rotation (gap a g) (u i) := by
  let q (i : A) := w i / m
  have r : ∑ i, q i = 1 := by simp only [q,← sum_div,d,div_self l.ne']
  obtain ⟨Y,f,s,v,e,b,g,t,k,c⟩ := Onset.compress (gap a)
    (Empty.elim : Empty → ℝ) u q (fun i => (div_pos (h i) l).le) r
  refine ⟨Y,f,s,fun i => m * v i,?_,e,b,fun i => mul_pos l (g i),?_,?_⟩
  · simpa only [FiniteDial.count,Fintype.card_ofIsEmpty,Nat.add_zero] using k
  · rw [← mul_sum,t,mul_one]
  intro j
  simp only [Complex.ofReal_mul,mul_assoc,← mul_sum,moment c]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← Complex.ofReal_mul,show m*q i = w i from mul_div_cancel₀ _ l.ne']

end ClockNetwork.PhaseCode
