import ModularTime.AreaShiftPositive

/-! A finite estimate in terms of the uniform spectral error. The speed
parameter here is still the rescaled chord length. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def fraction (q y : ℝ) := q*π/(q+correction y)
def target (q b : ℝ) := max 0 (fraction q (min (b/π) 1)-b)

variable {q b x δ : ℝ} {D : ℝ → ℝ}

theorem split_param (hb : 0 ≤ b) : min (b/π) 1 ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (div_nonneg hb pi_pos.le) zero_le_one,min_le_right _ _⟩

theorem fraction_error (hq : 0 < q) (hx : x ∈ Icc (0:ℝ) 1) :
    |fraction q x-linear q x| ≤ 4/q^2 := by
  obtain ⟨h1,h2⟩ := correction_range hx
  have hh : fraction q x-linear q x = π*correction x^2/(q*(q+correction x)) := by
    unfold fraction linear
    field_simp
    ring
  rw [hh,abs_of_nonneg (by positivity),sq q]
  apply div_le_div₀ (by norm_num) _ (by positivity) (by gcongr; linarith)
  exact (mul_le_of_le_one_right pi_pos.le (pow_le_one₀ h1.le h2)).trans pi_lt_four.le

theorem estimate (e : Edge D) (hcap : D 1 ≤ π) (hq : 16 ≤ q) (he : δ ≤ 1/q)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, |D x-linear q x| ≤ δ) :
    Approx D (linear q) π (8/q) δ := by
  have hp : 0 < q := by linarith
  refine ⟨e,hcap,pi_pos,?_,by positivity,?_,?_,fun x hx => hd x hx,
    fun _ hx _ hy => linear_lip hp hx hy⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith [pi_gt_three]
  · exact (abs_nonneg _).trans (hd 1 (right_mem_Icc.mpr zero_le_one))
  intro x hx
  apply (abs_sub_le _ (linear q x) _).trans
  apply (add_le_add ((hd x hx).trans he) (linear_bound hp hx)).trans
  rw [← add_div]
  gcongr
  norm_num

theorem price_chord (a : Approx D (linear q) π (8/q) δ) (hq : 0 < q) (hb : 0 ≤ b) :
    |value D b-target q b| ≤ δ+68/q^2 := by
  have hr : |predicted (linear q) π b-target q b| ≤ 4/q^2 := by
    unfold predicted target
    rw [max_comm 0,max_comm 0]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_right,abs_sub_comm]
    exact fraction_error hq (split_param hb)
  apply (abs_sub_le _ _ _).trans ((add_le_add (a.uniform hb) hr).trans ?_)
  rw [add_assoc]
  gcongr
  field_simp
  linarith only [pi_gt_three]

end ModularTime.Gowdy.HistoryReader.Shift
