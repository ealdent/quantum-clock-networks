import ModularTime.AreaReadCircle

/-! A bounded number of exponentials cannot first become visible after
an arbitrarily long sequence of limiting zeros. Frequencies and coefficients
may both change along the limiting filter. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {I W : Type*} {l : Filter W}

def sample (s : Finset I) (c z : W → I → ℂ) (n : ℕ) (w : W) :=
  ∑ i ∈ s, c w i * (z w i)^n

theorem mult_zero {x y : W → ℂ} (hx : ∀ w, ‖x w‖ ≤ 1)
    (hy : Tendsto y l (𝓝 0)) : Tendsto (fun w => x w * y w) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun w => ‖y w‖) _ (tendsto_zero_iff_norm_tendsto_zero.mp hy)
  intro w
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hx w)

theorem reduce [DecidableEq I] {s : Finset I} {i : I} (hi : i ∉ s)
    (c z : W → I → ℂ) (n : ℕ) (w : W) :
    sample (insert i s) c z (n+1) w - z w i * sample (insert i s) c z n w =
      sample s (fun w j => c w j * (z w j - z w i)) z n w := by
  simp only [sample,Finset.sum_insert hi,mul_add,Finset.mul_sum]
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  rw [show c w i*z w i^(n+1)-z w i*(c w i*z w i^n)=0 by ring,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem propagate (s : Finset I) (z : W → I → ℂ) (hz : ∀ w i, ‖z w i‖ ≤ 1)
    (c : W → I → ℂ)
    (h : ∀ n < s.card, Tendsto (sample s c z n) l (𝓝 0)) :
    ∀ n, Tendsto (sample s c z n) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => intro n; simpa [sample] using
      (tendsto_const_nhds (x := (0:ℂ)) (f := l))
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    have hr := ih (fun w j => c w j * (z w j - z w i)) (by
      intro n hn
      have hn₁ := h (n+1) (by omega)
      have hn₂ := mult_zero (fun w => hz w i) (h n (by omega))
      simpa only [sub_zero,reduce hi] using hn₁.sub hn₂)
    intro n
    induction n with
    | zero => exact h 0 (by omega)
    | succ n hn =>
      have hu := (hr n).add (mult_zero (fun w => hz w i) hn)
      simp only [add_zero] at hu
      exact hu.congr' (Eventually.of_forall fun w => by
        rw [← reduce hi,sub_add_cancel])

end ModularTime.Gowdy.HistoryReader.Level
