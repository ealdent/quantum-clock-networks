import ModularTime.AreaLevelRecurrence

/-! A pointwise limit of a bounded number of characters which vanishes
near zero must vanish everywhere. No regularity of the limiting function is assumed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {I W : Type*} {l : Filter W}

def wave (s : Finset I) (c : W → I → ℂ) (k : W → I → ℝ) (t : ℝ) (w : W) :=
  ∑ i ∈ s, c w i * rotate (k w i*t)

theorem regular_sample (s : Finset I) (c : W → I → ℂ) (k : W → I → ℝ)
    (t : ℝ) (n : ℕ) :
    wave s c k (n*t) = sample s c (fun w i => rotate (k w i*t)) n := by
  funext w
  apply Finset.sum_congr rfl
  intro i _
  rw [Grid.rotate_nat,show k w i*(n*t) = n*(k w i*t) by ring]

theorem small_mesh {r : ℝ} (hr : 0 < r) (t : ℝ) (m : ℕ) :
    ∃ (N : ℕ) (d : ℝ), N*d=t ∧ ∀ j : ℕ, j < m → |j*d| < r := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((m:ℝ)*|t|/r)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  refine ⟨N,t/N,mul_div_cancel₀ _ hn.ne',?_⟩
  intro j hj
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hn,
      ← mul_div_assoc,div_lt_iff₀ hn]
  have h : (j:ℝ) ≤ m := by exact_mod_cast hj.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (abs_nonneg t))
    (by linarith only [(div_lt_iff₀ hr).mp hN])

theorem zero_everywhere {r : ℝ} (hr : 0 < r)
    (s : Finset I) (c : W → I → ℂ) (k : W → I → ℝ)
    (h : ∀ x : ℝ, |x| < r → Tendsto (wave s c k x) l (𝓝 0)) (t : ℝ) :
    Tendsto (wave s c k t) l (𝓝 0) := by
  obtain ⟨N,d,he,hd⟩ := small_mesh hr t s.card
  rw [← he,regular_sample]
  refine propagate _ _ (fun w i => (rotate_norm _).le) _ ?_ _
  intro j hj
  rw [← regular_sample]
  exact h _ (hd j hj)

theorem limit_zero [l.NeBot] {r : ℝ} (hr : 0 < r)
    (s : Finset I) (c : W → I → ℂ) (k : W → I → ℝ)
    (g : ℝ → ℂ) (hg : ∀ t, Tendsto (wave s c k t) l (𝓝 (g t)))
    (h : ∀ x : ℝ, |x| < r → g x = 0) (t : ℝ) : g t=0 := by
  apply tendsto_nhds_unique (hg t)
  exact zero_everywhere hr s c k (fun x hx => (h x hx) ▸ hg x) t

end ModularTime.Gowdy.HistoryReader.Level
