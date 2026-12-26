import Formal.ClockCloningSingleResult

/-!
Exact rational brackets for the price of insisting on just one successful Kraus operator at six levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

open MeasureTheory
open scoped RingHaar

namespace Single
open Unique Operational

theorem width_le {b : ℝ} (h : 0 ≤ a) (l : a ≤ b) : width d b ≤ width d a :=
  sum_le_sum fun q _ => shrinking h l q

theorem bracket {t b : ℝ} (h : 0 ≤ a) (p : a ≤ t) (q : t ≤ b) :
    volume d b / width d a / d ≤ rate d t ∧ rate d t ≤ volume d a / width d b / d := by
  have w := h.trans p
  have z := w.trans q
  exact ⟨div_le_div_of_nonneg_right
    (div_le_div₀ (volume_pos w).le (volume_le w q) (width_pos w) (width_le h p))
    (Ensemble.dp d).le,div_le_div_of_nonneg_right
    (div_le_div₀ (volume_pos h).le (volume_le h p) (width_pos z) (width_le w q))
    (Ensemble.dp d).le⟩

theorem six_width (b : ℝ) : width 6 b = ∑ i ∈ range 6, termAt b i := by
  rw [← index_sum (d:=6) (fun i => termAt b i)]
  simp only [width,perEntry,Witness.price,excess,Witness.capacity,Witness.count,
    widthAt,termAt,reciprocal,Nat.cast_ofNat]

theorem unweighted : rate 6 0 = 3/4 := by
  rw [rate,six_volume,six_width]
  norm_num [sum_range_succ,widthAt,termAt,reciprocal]

set_option maxHeartbeats 2400000 in
theorem rational :
    9866727313/10000000000 ≤ volume 6 high / width 6 low / 6 ∧
    volume 6 low / width 6 high / 6 ≤ 9866727315/10000000000 := by
  rw [six_volume,six_volume,six_width,six_width]
  norm_num [sum_range_succ,low,high,widthAt,termAt,reciprocal]

theorem six : ∃ a : ℝ, 0 ≤ a ∧ accuracy 6 a = 99/100 ∧
    9866727313/10000000000 ≤ rate 6 a ∧ rate 6 a ≤ 9866727315/10000000000 ∧
    15196543/10000000000 ≤ Cloning.success 6 a - rate 6 a ∧
    Cloning.success 6 a - rate 6 a ≤ 15196546/10000000000 := by
  obtain ⟨a,g,k⟩ := crosses
  obtain ⟨u,v⟩ := bracket (d:=6) low_pos g.1 g.2
  obtain ⟨r,s⟩ := interval (d:=6) low_pos g.1 g.2
  rw [Nat.cast_ofNat] at u v r s
  have x := rational.1.trans u
  have y := v.trans rational.2
  refine ⟨a,low_pos.trans g.1,k,x,y,?_,?_⟩
  · linarith [Cloning.rational.1.trans r]
  linarith [s.trans Cloning.rational.2]

end Single

end ClockNetwork.Cloning
