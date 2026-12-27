import Formal.ClockInterveneDesign

/-! Exact minimax distance in aligned double clicks when the hidden dimension is capped per trial and the source may randomize before the settings. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Budget
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ}
variable [NeZero m] [NeZero d]

theorem valley (k : d < m) {n : ℕ} (h : ¬m ∣ n) :
    average k n = threshold m d := by
  obtain ⟨a,_,g⟩ := positive k
  have u := (count_pos m).ne'
  have v : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have w : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have r := (eq_div_iff a.ne').mpr ((mul_comm _ _).trans
    (moment (tones_unit m n) (tones_off h) (Fin.castLEEmb k.le)))
  rw [average_form]
  simp only [Fin.castLEEmb,Function.Embedding.coeFn_mk] at r
  rw [r]
  unfold threshold fraction peak
  field_simp

theorem summit (k : d < m) {n : ℕ} (h : m ∣ n) :
    average k n = peak m - threshold m d := by
  obtain ⟨_,_,g⟩ := positive k
  have u := (count_pos m).ne'
  have v : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have w : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [average_form]
  simp only [tones_on h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Complex.norm_natCast]
  change (count m)⁻¹ * (count m * (d:ℝ)^2 * _ * _ * _) = _
  unfold threshold fraction peak
  field_simp
  ring

theorem all_choices (k : d < m) (n : ℕ) :
    |average k n - proposed m (Fin.last n,Fin.last n) (true,true)| = threshold m d := by
  have e : 0 ≤ threshold m d := by
    obtain ⟨_,u,v⟩ := positive k
    unfold threshold peak
    positivity
  rw [ideal]
  split
  · rename_i h
    rw [summit k h,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg e]
  · rename_i h
    rw [valley k h,sub_zero,abs_of_nonneg e]

theorem optimal (k : d < m) (δ : ℝ) :
    (∃ p, lottery m d p ∧ agrees m p δ) ↔ threshold m d ≤ δ := by
  constructor
  · rintro ⟨p,g,v⟩
    exact lower k g v
  intro h
  refine ⟨average k,possible k,fun n _ => ?_⟩
  rw [← ideal]
  exact (all_choices k n).trans_le h
end Budget
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
