import ClockFlow.ReadingCost

/-! Infinitesimal relative widths force the classical entanglement
fraction ceiling. Only continuity on the original state is used. -/
noncomputable section
namespace ClockFlow.Broadcast
open Real Set Wedge
variable {a b c d m r s t R T w : ℝ} {k : ℕ}

open Filter Topology
variable {f ρ : ℕ → ℝ} {q : ℝ} {δ : ℝ → ℝ}

def Quiet (q : ℝ) (f : ℕ → ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, f n < q+ε

theorem thin (h : Tendsto ρ atTop (𝓝 0))
    (u : ContinuousAt δ 0) (v : δ 0=0)
    (k : ∀ n k : ℕ, 0<k → ∀ η : ℝ, (∀ i : Fin k, δ (rapidity (ρ n) i) ≤ η) →
      f n ≤ q+(1-q)/k+η) : Quiet q f := by
  intro ε e
  obtain ⟨l,j⟩ := exists_nat_gt (|1-q|/(ε/2))
  have m : (0:ℝ)<l := lt_of_le_of_lt (by positivity) j
  have z : (1-q)/(l:ℝ) < ε/2 := by
    rw [div_lt_iff₀ m,mul_comm]
    exact (le_abs_self _).trans_lt ((div_lt_iff₀ (by positivity)).mp j)
  have a : ∀ᶠ n in atTop, ∀ i : Fin l, δ (rapidity (ρ n) i) ≤ ε/2 := by
    rw [eventually_all]
    intro i
    have s := h.const_mul ((i.val:ℝ)-((l:ℝ)-1)/2)
    rw [mul_zero] at s
    have d := u.tendsto.comp s
    rw [v] at d
    exact (d.eventually (gt_mem_nhds (half_pos e))).mono (fun _ t => le_of_lt t)
  filter_upwards [a] with n w
  linarith [k n l (Nat.cast_pos.mp m) _ w]

theorem only (h : Quiet q f) (v : ∀ᶠ n in atTop, r ≤ f n) : r ≤ q := by
  by_contra! t
  obtain ⟨n,a,b⟩ := ((h (r-q) (sub_pos.mpr t)).and v).exists
  linarith

end ClockFlow.Broadcast
