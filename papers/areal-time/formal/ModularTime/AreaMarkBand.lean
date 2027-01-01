import ModularTime.AreaMarkWindow

/-! Exact counting of ordered pairs at a fixed positive delay and
bounds on entries inside the coherent window. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1250000

variable {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {f : Fin m → Fin m → ℝ}

def band (n : ℕ) (f : Fin m → Fin m → ℝ) (i j : Fin m) :=
  ∑ k ∈ Ico 1 n, if i.val+k = j.val then f i j else 0

def lagSum (f : Fin m → Fin m → ℝ) (k : ℕ) :=
  ∑ l : Fin (m-k), f (firstMark m k l) (laterMark m k l)

theorem lagSum_eq (f : Fin m → Fin m → ℝ) (k : ℕ) :
    lagSum f k = ∑ i, ∑ j, if i.val+k = j.val then f i j else 0 := by
  rw [lagSum,← sum_product' univ univ
    (fun i j : Fin m => if i.val+k = j.val then f i j else 0),← sum_filter]
  apply sum_bij (fun i _ => (firstMark m k i,laterMark m k i))
  · intro i _
    simp [firstMark,laterMark]
  · intro i _ j _ h
    exact firstMark_injective m k (congrArg Prod.fst h)
  · rintro ⟨i,j⟩ h
    simp only [mem_filter,mem_product,mem_univ,true_and] at h
    exact ⟨⟨i.val,by omega⟩,mem_univ _,Prod.ext rfl (Fin.ext h)⟩
  · intro i _
    rfl

theorem total_band (f : Fin m → Fin m → ℝ) (n : ℕ) :
    (∑ i, ∑ j, band n f i j) = ∑ k ∈ Ico 1 n, lagSum f k := by
  simp_rw [lagSum_eq,band]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem band_nonneg (hf : ∀ i j, 0 ≤ f i j) (n : ℕ) (i j : Fin m) :
    0 ≤ band n f i j := by
  apply sum_nonneg
  intro k _
  split_ifs
  · exact hf _ _
  exact le_rfl

theorem taper_norm (A : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) (i j : Fin m)
    (h : i.val < j.val) : ‖taper n A i j‖ ≤ band n (fun a b => ‖A a b‖) i j := by
  rw [taper_apply A i j h.le,norm_smul,norm_mul,Complex.norm_natCast,Real.norm_of_nonneg
    (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  by_cases hn : j.val-i.val < n
  · have hs : j.val-i.val ∈ Ico 1 n := mem_Ico.mpr ⟨by omega,hn⟩
    refine le_trans (b:=‖A i j‖) ?_ ?_
    · have hc : (↑(n-(j.val-i.val) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
      rw [← mul_assoc]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact (inv_mul_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)).mpr
        (by rw [mul_one]; exact hc)
    · unfold band
      refine le_trans ?_ (single_le_sum (f:=fun k => if i.val+k=j.val then ‖A i j‖ else 0)
        (fun _ _ => by dsimp only; split_ifs <;> positivity) hs)
      simp [Nat.add_sub_of_le h.le]
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt hn),Nat.cast_zero,zero_mul,mul_zero]
  exact band_nonneg (fun _ _ => norm_nonneg _) n _ _

end ModularTime.Gowdy.HistoryReader.Marks
