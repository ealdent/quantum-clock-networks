import ModularTime.AreaMarkBand

/-! A single tapered Gram reader with per-state and mean bounds,
for subnormalized columns and an arbitrary finite collection of tags. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1300000

variable {T : Type*} [Fintype T] {m n : ℕ}
  {A : Matrix (Fin m) (Fin m) ℂ} {F : T → Matrix (Fin m) (Fin m) ℂ}

def visible (F : T → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : ℝ :=
  ∑ l, ‖F l i j‖

theorem visible_pos (F : T → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    0 ≤ visible F i j := sum_nonneg (fun _ _ => norm_nonneg _)

theorem visible_upper (F : T → Matrix (Fin m) (Fin m) ℂ)
    (n : ℕ) (i j : Fin m) (h : i.val < j.val) :
    visible (fun l => taper n (F l)) i j ≤ band n (visible F) i j := by
  refine (sum_le_sum (fun l _ => taper_norm (F l) n i j h)).trans ?_
  unfold band visible
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  by_cases hk : i.val+k=j.val <;> simp [hk]

theorem visible_symmetric (hf : ∀ l, (F l).PosSemidef)
    (i j : Fin m) : visible F i j = visible F j i := by
  apply sum_congr rfl
  intro l _
  rw [← (hf l).isHermitian.apply i j,norm_star]

theorem visible_both (hf : ∀ l, (F l).PosSemidef)
    (n : ℕ) (i j : Fin m) (h : i ≠ j) :
    visible (fun l => taper n (F l)) j i ≤ band n (visible F) i j+band n (visible F) j i := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [visible_symmetric (fun l => taper_positive (hf l) n)]
    exact (visible_upper F n i j h).trans (le_add_of_nonneg_right (band_nonneg (visible_pos _) n _ _))
  exact (visible_upper F n j i h).trans (le_add_of_nonneg_left (band_nonneg (visible_pos _) n _ _))

def loss (R : T → Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :=
  ∑ l, ((∑ j, ‖R l j i‖^2) - ‖R l i i‖^2)

theorem local_reader (hf : ∀ l, (F l).PosSemidef) (n : ℕ) :
    ∃ R : T → Matrix (Fin m) (Fin m) ℂ, (∀ l, (R l)ᴴ*(R l) = taper n (F l)) ∧
     (∀ i, 2*loss R i ≤ ∑ j, (band n (visible F) i j + band n (visible F) j i)) ∧
       (∑ i, loss R i) ≤ ∑ k ∈ Ico 1 n, lagSum (visible F) k := by
  obtain ⟨R,hr,he⟩ := label_reader (fun l => taper_positive (hf l) n)
  have hb := band_nonneg (visible_pos F) n
  have h (i : Fin m) : 2*loss R i ≤ ∑ j, (band n (visible F) i j + band n (visible F) j i) := by
    apply (he i).trans
    refine (sum_le_sum (s:=univ.erase i) (fun j hj =>
      visible_both hf n i j (mem_erase.mp hj).1.symm)).trans ?_
    exact sum_le_univ_sum_of_nonneg (fun j => add_nonneg (hb i j) (hb j i))
  refine ⟨R,hr,h,?_⟩
  have he := sum_le_sum (s:=univ) (fun i _ => h i)
  simp_rw [sum_add_distrib] at he
  have hs : (∑ i, ∑ j, band n (visible F) j i) = ∑ i, ∑ j, band n (visible F) i j :=
    sum_comm
  rw [← mul_sum,hs,total_band] at he
  linarith only [he]

end ModularTime.Gowdy.HistoryReader.Marks
