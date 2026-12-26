import ClockFlow.ProbeMass

/-! Cross terms between the ordinary and rescaled sine systems
vanish above the diagonal. Only the first omitted term survives. -/
noncomputable section
namespace ClockFlow.Gallery
open Real Finset FiniteSignal
variable {N j k l : ℕ}

def atom (N k l j : ℕ) :=
  sin (β N j) * sin (k * θ N j) / sin (θ N j) * mode N l j

def mix (N k l : ℕ) := ∑ j ∈ range (N+1), atom N k l j

theorem zero_mode (N l : ℕ) : mix N 0 l = 0 := by simp [mix,atom]

theorem wall (N k : ℕ) : mix N k (N+1) = 0 := by
  simp [mix,atom,mode,show (N+1+1:ℝ)=N+2 by ring,against]

theorem start (h : l ≤ N) :
    mix N 1 l = if l = 0 then (N+2:ℝ)/2 else 0 := by
  have w : mix N 1 l = ∑ j ∈ range (N+1), mode N 0 j * mode N l j := by
    apply sum_congr rfl
    intro j d
    rw [atom,Nat.cast_one,one_mul,mul_div_cancel_right₀ _
      (theta_pos (Nat.le_of_lt_succ (mem_range.mp d))).ne']
    simp [mode]
  rw [w]
  split_ifs with e
  · subst l; simpa only [pow_two] using norm (Nat.zero_le N)
  exact different (Nat.zero_le N) h (Ne.symm e)

theorem two_sin (x : ℝ) (k : ℕ) :
    sin ((↑(k+2:ℕ):ℝ)*x)+sin (k*x) = 2*cos x*sin ((↑(k+1:ℕ):ℝ)*x) := by
  have e : (↑(k+2:ℕ):ℝ)*x = (↑(k+1:ℕ):ℝ)*x+x := by push_cast; ring
  have f : (k:ℝ)*x = (↑(k+1:ℕ):ℝ)*x-x := by push_cast; ring
  rw [e,f,sin_add,sin_sub]
  ring

theorem recur (N k l : ℕ) :
    cos (tilt N) * (mix N (k+2) (l+1) + mix N k (l+1)) =
      mix N (k+1) (l+2)+mix N (k+1) l := by
  unfold mix
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j h
  have d := Nat.le_of_lt_succ (mem_range.mp h)
  have m : mode N (l+2) j+mode N l j = 2*cos (β N j)*mode N (l+1) j := by
    have u := two_sin (β N j) (l+1)
    rw [show l+1+2=l+2+1 by omega] at u
    simpa only [mode,Nat.cast_succ] using u
  have s := two_sin (θ N j) k
  have q := theta_cos d
  rw [q] at s
  have p := tilt_cos N
  unfold atom
  rw [← mul_add,m,← add_mul,← add_div,← mul_add,s]
  field_simp

theorem diagonal (N k : ℕ) : ∀ l, k ≤ l → l ≤ N+1 →
    mix N k l = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => exact fun l _ _ => zero_mode _ _
  | one =>
    intro l r d
    rcases eq_or_lt_of_le d with e|e
    · rw [e,wall]
    rw [start (Nat.le_of_lt_succ e),if_neg (by omega)]
  | more k h g =>
    intro l r d
    rcases eq_or_lt_of_le d with e|e
    · rw [e,wall]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have z := recur N k l
    rw [h _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega),
      add_zero,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_left (tilt_cos N).ne'

theorem leading (h : k ≤ N) : mix N (k+1) k * cos (tilt N)^k = (N+2:ℝ)/2 := by
  induction k with
  | zero => rw [zero_add,start h,if_pos rfl,pow_zero,mul_one]
  | succ k ih =>
    have z := recur N k k
    rw [diagonal N k (k+1) (by omega) (by omega),diagonal N (k+1) (k+2) (by omega) (by omega),
      add_zero,zero_add] at z
    rw [pow_succ',← mul_assoc,mul_comm (mix _ _ _),z]
    exact ih (by omega)

end ClockFlow.Gallery
