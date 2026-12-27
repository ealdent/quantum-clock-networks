import Formal.ClockSpectralDirectionMoments

/-!
Group together terms with the same total frequency.
Compatibility prevents a phase disagreement inside any
one group, even at exact rational resonances.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}

open PhaseCode

def phase (ω : I → ℝ) (z : I → ℂ) (m : ℕ) (x : Set.range (move ω m)) :=
  word z (fun i => (x.property.choose i).val)

theorem collect (h : SpectralDirection.Compatible ω z) (m : ℕ) :
    ∑ x, grouped (move ω m) (Density.coefficient m z) x * phase ω z m x =
    (∏ i, z i)^m := by
  rw [← centered z m,← sum_fiberwise univ (Set.rangeFactorization (move ω m))]
  apply sum_congr rfl
  intro x _
  rw [grouped,sum_mul]
  refine sum_congr rfl fun i d => ?_
  have e : move ω m i = x.val := congrArg Subtype.val (mem_filter.mp d).2
  exact congrArg (Density.coefficient m z i * ·) (h _ _ (x.property.choose_spec.trans e.symm))

theorem substantial (h : SpectralDirection.Compatible ω z) (p : ∀ i, ‖z i‖ = 1)
    {q : ℝ} (a : 0 ≤ q) {m : ℕ} (d : ((m:ℝ)+1)^Fintype.card I * q < 1) :
    ∃ x, q < ‖grouped (move ω m) (Density.coefficient m z) x‖ := by
  by_contra! l
  have b : (Fintype.card (Set.range (move ω m)):ℝ) ≤ ((m:ℝ)+1)^Fintype.card I := by
    have k := Fintype.card_range_le (move ω m)
    simpa [Box] using (show (Fintype.card (Set.range (move ω m)):ℝ) ≤
      Fintype.card (Box I m) by exact_mod_cast k)
  have g : ‖∑ x, grouped (move ω m) (Density.coefficient m z) x * phase ω z m x‖ = 1 := by
    rw [collect h,norm_pow,norm_prod]
    simp [p]
  apply d.not_ge
  apply g.ge.trans
  apply (norm_sum_le _ _).trans
  have f (x : Set.range (move ω m)) :
      ‖grouped (move ω m) (Density.coefficient m z) x * phase ω z m x‖ ≤ q := by
    rw [norm_mul,phase,SpectralDirection.magnitude p,mul_one]
    exact l x
  apply (sum_le_sum fun i _ => f i).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right b a

end ClockNetwork.SpectralDirection
