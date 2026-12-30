import ModularTime.Chord

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
/-! An estimate for the diagonal and fixed-endpoint equations.
The bound is independent of the number of measurements. -/
variable {N : ℕ} {d e : ℝ}

theorem contract (u : ℕ → ℝ) (he : 0 ≤ e)
    (split : ∀ i, i+i ≤ N → 2*|u i| ≤ |u (i+i)|+d)
    (other : ∀ i j, i+j = N → |u j| ≤ |u i|+e) :
    ∀ i, i ≤ N → |u i| ≤ d+2*e := by
  obtain ⟨m,h,k⟩ := exists_max_image (range (N+1)) (fun j => |u j|)
    ⟨0,mem_range.mpr (by omega)⟩
  rw [mem_range] at h
  have first (i) (hi : i+i ≤ N) : 2*|u i| ≤ |u m|+d :=
    (split i hi).trans (add_le_add_right (k (i+i) (mem_range.mpr (by omega))) _)
  have top : |u m| ≤ d+2*e := by
    by_cases p : m+m ≤ N
    · linarith [first m p]
    linarith [first (N-m) (by omega), other (N-m) m (by omega)]
  exact fun i hi => (k i (mem_range.mpr (by omega))).trans top

def sampled (N i j : ℕ) := (i = j ∧ i+j ≤ N) ∨ i+j = N

theorem log_contraction (u : ℕ → ℝ) (h : u 0 = 0) (hd : 0 ≤ d)
    (test : ∀ i j, sampled N i j → |u i + u j + u (i+j)| ≤ d) :
    ∀ i, i ≤ N → |u i| ≤ 4*d := by
  have e : |u N| ≤ d/2 := by
    have q := test 0 N (.inr (zero_add N))
    rw [zero_add,h,zero_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at q
    linarith
  rw [show 4*d=d+2*(d+d/2) by ring]
  apply contract u (by linarith)
  · intro i t
    have q := test i i (.inl ⟨rfl,t⟩)
    calc
      _ = |(u i+u i+u (i+i))-u (i+i)| := by
        rw [add_sub_cancel_right,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  intro i j t
  have q := test i j (.inr t)
  rw [t] at q
  rw [show u j = (u i+u j+u N)-(u i+u N) by ring]
  exact (abs_sub _ _).trans (by linarith [abs_add_le (u i) (u N)])

theorem phase_contraction (u : ℕ → ℝ) (h : u N = 0) (hd : 0 ≤ d)
    (test : ∀ i j, sampled N i j → |u i + u j - u (i+j)| ≤ d) :
    ∀ i, i ≤ N → |u i| ≤ 3*d := by
  rw [show 3*d=d+2*d by ring]
  apply contract u hd
  · intro i t
    have q := test i i (.inl ⟨rfl,t⟩)
    calc
      _ = |(u i+u i-u (i+i))+u (i+i)| := by
        rw [sub_add_cancel,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  intro i j t
  have q := test i j (.inr t)
  rw [t,h,sub_zero] at q
  rw [show u j = (u i+u j)-u i by ring]
  exact (abs_sub _ _).trans (by linarith)
end
end ModularTime.Slices
