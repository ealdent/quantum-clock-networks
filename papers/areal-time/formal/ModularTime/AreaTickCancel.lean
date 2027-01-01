import ModularTime.AreaTickSupport

/-! One auxiliary coordinate per forbidden pair cancels its overlap exactly.
Both endpoints pay the absolute overlap in squared norm. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
variable {m q : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}

def amp (z : ℂ) : ℂ := ↑(√‖z‖)

theorem amp_norm (z : ℂ) : ‖amp z‖^2 = ‖z‖ := by
  rw [amp,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (norm_nonneg _)]

theorem partner_norm (z : ℂ) : ‖-z/amp z‖^2 = ‖z‖ := by
  rw [norm_div,div_pow,norm_neg,amp_norm]
  by_cases hz : z=0
  · simp [hz]
  rw [sq,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]

theorem cancellation (z : ℂ) : ⟪amp z,-z/amp z⟫_ℂ = -z := by
  rw [RCLike.inner_apply]
  have ha : starRingEnd ℂ (amp z) = amp z := Complex.conj_ofReal _
  rw [ha]
  by_cases hz : z=0
  · simp [hz]
  have hh : amp z ≠ 0 := by
    intro h
    have he := amp_norm z
    rw [h,norm_zero,zero_pow (by decide)] at he
    exact (norm_ne_zero_iff.mpr hz) he.symm
  exact div_mul_cancel₀ _ hh

def patch (q : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (k : Fin m) (p : Fin m × Fin m) : ℂ :=
  if p.1.val+q ≤ p.2.val then
    if k=p.1 then amp (A p.1 p.2) else if k=p.2 then -(A p.1 p.2)/amp (A p.1 p.2) else 0
  else 0

theorem patch_term (hq : 0 < q) {i j : Fin m} (h : i.val+q ≤ j.val)
    (p : Fin m × Fin m) :
    ⟪patch q A i p,patch q A j p⟫_ℂ =
      if p=(i,j) then -A i j else 0 := by
  by_cases hp : p=(i,j)
  · subst p
    have hn : j ≠ i := by omega
    simp only [patch,h,hn,if_true,if_false]
    exact cancellation _
  rw [if_neg hp]
  obtain ⟨a,b⟩ := p
  have hne : a ≠ i ∨ b ≠ j := by
    by_contra! hn
    exact hp (Prod.ext hn.1 hn.2)
  simp only [patch]
  split_ifs <;> first | exact inner_zero_left _ | exact inner_zero_right _ | omega

theorem patch_cancel (hq : 0 < q) {i j : Fin m} (h : i.val+q ≤ j.val) :
    (∑ p, ⟪patch q A i p,patch q A j p⟫_ℂ) = -A i j := by
  simp_rw [patch_term hq h]
  simp

end ModularTime.Gowdy.HistoryReader.Ticks
