import ModularTime.AreaMarkLocal
import ModularTime.AreaTickReader

/-! Postponing the first charged lag and summing the remaining error estimate over
the entire list. There may be arbitrarily many observable tags. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
open Marks (visible band lagSum taper)
open scoped ComplexOrder MatrixOrder

variable {m q : ℕ} {T : Type*} [Fintype T]
    {F : T → Matrix (Fin m) (Fin m) ℂ}

def trim (q : ℕ) (f : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  if i.val+q ≤ j.val then f i j else 0

theorem trimmed (q k : ℕ) (f : Fin m → Fin m → ℝ) :
    lagSum (trim q f) k = if q ≤ k then lagSum f k else 0 := by
  unfold lagSum trim
  by_cases h : q ≤ k <;> simp [Marks.firstMark,Marks.laterMark,h]

theorem trimmed_total (hq : 0 < q) (f : Fin m → Fin m → ℝ) (n : ℕ) :
    (∑ i, ∑ j, band n (trim q f) i j) = ∑ k ∈ Ico q n, lagSum f k := by
  rw [Marks.total_band]
  simp_rw [trimmed]
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter,mem_Ico]
  omega

theorem many_far (hq : 0 < q) (F : T → Matrix (Fin m) (Fin m) ℂ) (n : ℕ)
    (i j : Fin m) :
    (∑ l, far q (taper n (F l)) i j) ≤ band n (trim q (visible F)) i j := by
  by_cases h : i.val+q ≤ j.val
  · have hb := Marks.visible_upper F n i j (by omega)
    simpa [far,h,trim,band,visible] using hb
  simp [far,h,trim,band]

def reader (F : T → Matrix (Fin m) (Fin m) ℂ) (n q : ℕ) (l : T) :=
  window q (taper n (F l))

theorem each_loss (hq : 0 < q) (hf : ∀ l, (F l).PosSemidef) (n : ℕ) (i : Fin m) :
    (∑ l, loss q (reader F n q l) i) ≤
      ∑ j, (band n (trim q (visible F)) i j + band n (trim q (visible F)) j i) := by
  apply (sum_le_sum (fun l _ => window_loss hq (Marks.taper_positive (hf l) n) i)).trans
  simp only [bill,sum_add_distrib]
  exact add_le_add (sum_comm.trans_le (sum_le_sum fun j _ => many_far hq F n i j))
    (sum_comm.trans_le (sum_le_sum fun j _ => many_far hq F n j i))

theorem collective_loss (hq : 0 < q) (hf : ∀ l, (F l).PosSemidef) (n : ℕ) :
    (∑ i, ∑ l, loss q (reader F n q l) i) ≤
       2*∑ k ∈ Ico q n, lagSum (visible F) k := by
  apply (sum_le_sum (s:=univ) (fun i _ => each_loss hq hf n i)).trans
  simp_rw [sum_add_distrib]
  have hs (f : Fin m → Fin m → ℝ) : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [hs (band n (trim q (visible F))),trimmed_total hq,two_mul]

end ModularTime.Gowdy.HistoryReader.Ticks
