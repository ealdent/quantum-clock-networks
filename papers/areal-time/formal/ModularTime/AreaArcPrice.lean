import ModularTime.AreaArcMask

/-! The price of hiding a kernel. Solve the finite system used to
cancel the first harmonics and bound the weighted cost of all higher
harmonics given the two Fourier coefficient estimates. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Finset Real
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] [Nonempty I]
variable {m n : ℕ} {a z : ℝ}

theorem correction (T : Matrix I I ℝ) (r : I → ℝ)
    (hT : ∀ i, ∑ j, |T i j| ≤ 1/4) (hr : ∀ i, |r i| ≤ 3/2) :
    ∃ u : I → ℝ, (∀ i, u i - ∑ j, T i j * u j = r i) ∧ ∀ i, |u i| ≤ 2 := by
  let L := (LinearMap.id : (I → ℝ) →ₗ[ℝ] (I → ℝ)) - T.mulVecLin
  have h (u : I → ℝ) (c : ℝ) (hu : ∀ i, |L u i| ≤ c) : ∀ i, |u i| ≤ 4*c/3 := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |u j|) univ_nonempty
    have hh : |∑ j, T i j*u j| ≤ 1/4*|u i| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (hT i) (abs_nonneg (u i)))
      rw [sum_mul]
      refine sum_le_sum (fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (abs_nonneg _)
    have hj : |u i-(∑ j, T i j*u j)| ≤ c := hu i
    have hb := abs_add_le (u i-∑ j, T i j*u j) (∑ j, T i j*u j)
    rw [sub_add_cancel] at hb
    exact fun j => (hi j (mem_univ j)).trans (by linarith only [hh,hj,hb])
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    ext i
    have hh := h u 0 (by simp [hu]) i
    simpa using hh
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hinj r
  exact ⟨u,fun i => congrFun hu i,fun i => (h u (3/2) (hu.symm ▸ hr) i).trans (by norm_num)⟩

theorem inverse_steps (x : ℝ) (hx : 0 < x) :
    1/(x+1) ≤ log (x+1)-log x ∧ 1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  have he : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
  rw [he] at h
  exact ⟨by linarith,by field_simp; linarith⟩

def term (c : ℕ → ℝ) (k : ℕ) := (k:ℝ)*(1/k-c k)^2

theorem low_sum (hm : (m:ℝ) ≤ a) (ha : 0 < a) (c : ℕ → ℝ)
    (hc : ∀ k ∈ range m, |1/((k:ℝ)+1)-c (k+1)| ≤ z/a) :
    (∑ k ∈ range m, term c (k+1)) ≤ z^2 := by
  have h (k : ℕ) (hk : k ∈ range m) : term c (k+1) ≤ z^2/a := by
    unfold term
    push_cast
    apply (covered (by positivity) (hc k hk)).trans
    have he := (show (k:ℝ)+1 ≤ m by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)).trans hm
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg z))
      (sq_nonneg a)).trans_eq (by field_simp)
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ z^2/a)).trans_eq
    (mul_div_cancel₀ _ ha.ne')

theorem high_sum (hm : 1 ≤ m) (hn : m ≤ n) (ha : 0 < a)
    (hl : a ≤ (m:ℝ)+1) (hz : 0 ≤ z) (c : ℕ → ℝ)
    (hc : ∀ k ∈ Ico m n, |c (k+1)| ≤ z*a/((k:ℝ)+1)^2) :
    (∑ k ∈ Ico m n, term c (k+1)) ≤ log n-log m+2*(2*z+z^2) := by
  let C := (2*z+z^2)*a
  have hC : 0 ≤ C := by unfold C; positivity
  have h (k : ℕ) (hk : k ∈ Ico m n) :
      term c (k+1) ≤ (log ((k+1:ℕ):ℝ)-log k) + C * (1/(k:ℝ)-1/((k+1:ℕ):ℝ)) := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hm.trans (mem_Ico.mp hk).1
    have hh := inverse_steps _ hp
    have he : a ≤ (k:ℝ)+1 := hl.trans (by gcongr; exact (mem_Ico.mp hk).1)
    unfold term
    push_cast
    apply (uncovered (by positivity) ha he (hc k hk)).trans
    rw [show (2*z+z^2)*a/((k:ℝ)+1)^2 = C*(1/((k:ℝ)+1)^2) by unfold C; ring]
    exact add_le_add hh.1 (mul_le_mul_of_nonneg_left hh.2 hC)
  apply (sum_le_sum h).trans
  have h1 (k : ℕ) : 1/(k:ℝ)-1/((k+1:ℕ):ℝ) = -(1/((k+1:ℕ):ℝ))- -(1/(k:ℝ)) := by ring
  simp_rw [h1]
  rw [sum_add_distrib,← mul_sum,sum_Ico_sub (fun i => log (i:ℝ)) hn,
    sum_Ico_sub (fun i => -(1/(i:ℝ))) hn]
  apply add_le_add le_rfl
  apply le_trans (b:=C*(1/(m:ℝ))) (mul_le_mul_of_nonneg_left
    (by linarith only [show 0 ≤ 1/(n:ℝ) by positivity]) hC)
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold C
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (show a ≤ 2*(m:ℝ) by linarith)
    hz]

end ModularTime.Gowdy.Arc
