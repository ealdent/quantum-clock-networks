import ClockFlow.Decay

/-! Two signs of the same detuning. Small complex responses imply
both even and odd decay, including the factor on the even probes. -/
noncomputable section
namespace ClockFlow.Support
open Real
variable {s : ℝ}

def Fast (f : ℕ → ℝ) :=
  ∀ z ∈ Set.Ioo (exp (-1)) 1, ∃ K : ℝ, ∀ n : ℕ, |f n| ≤ K*z^n

theorem Fast.reduce {f g : ℕ → ℝ} {k : ℝ} (h : Fast f) (p : 0 ≤ k)
    (e : ∀ n, |g n| ≤ k*|f n|) : Fast g := by
  intro z hz
  obtain ⟨a,u⟩ := h z hz
  exact ⟨k*a,fun n => (e n).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (u n) p)⟩

def offset (s : ℝ) (n : ℕ) := √(sample s n^2-s^2)

theorem large (p : 0 < s) (n : ℕ) :
    1 ≤ offset s n ∧ sample s n ≤ (1+s)*offset s n := by
  have h := Nat.cast_nonneg (α := ℝ) n
  have e : 1 ≤ offset s n := by
    unfold offset sample
    exact (le_sqrt zero_le_one (by nlinarith)).mpr (by nlinarith)
  refine ⟨e,?_⟩
  have z : offset s n ^2 = sample s n^2-s^2 := sq_sqrt (by unfold sample; nlinarith)
  have y : sample s n ≤ offset s n+s := by
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith
  nlinarith

theorem read_signs (x y : ℂ) (t : ℝ) :
    ‖x‖ ≤ max ‖x+(t:ℂ)*Complex.I*y‖ ‖x-(t:ℂ)*Complex.I*y‖ ∧
    |t| * ‖y‖ ≤ max ‖x+(t:ℂ)*Complex.I*y‖ ‖x-(t:ℂ)*Complex.I*y‖ := by
  let u := (t:ℂ)*Complex.I*y
  have w (a b : ℂ) : ‖a+b‖ ≤ 2*max ‖a‖ ‖b‖ ∧ ‖a-b‖ ≤ 2*max ‖a‖ ‖b‖ := by
    have h : ‖a‖+‖b‖ ≤ 2*max ‖a‖ ‖b‖ := by
      linarith [le_max_left ‖a‖ ‖b‖,le_max_right ‖a‖ ‖b‖]
    exact ⟨(norm_add_le _ _).trans h,(norm_sub_le _ _).trans h⟩
  have r := w (x+u) (x-u)
  rw [show x+u+(x-u)=2*x by ring,show x+u-(x-u)=2*u by ring,norm_mul,norm_mul,
    Complex.norm_ofNat] at r
  have q : ‖u‖ = |t| * ‖y‖ := by simp [u]
  change ‖x‖ ≤ max ‖x+u‖ ‖x-u‖ ∧ |t| * ‖y‖ ≤ max ‖x+u‖ ‖x-u‖
  constructor <;> linarith [r.1,r.2]

theorem split_signs {x y : ℕ → ℂ} (p : 0 < s)
    (h : Fast (fun n => max ‖x n+(offset s n:ℂ)*Complex.I*y n‖
      ‖x n-(offset s n:ℂ)*Complex.I*y n‖)) :
    Fast (fun n => ‖x n‖) ∧ Fast (fun n => sample s n * ‖y n‖) := by
  constructor
  · apply h.reduce zero_le_one
    intro n
    rw [one_mul,abs_of_nonneg (norm_nonneg _)]
    exact (read_signs _ _ _).1.trans (le_abs_self _)
  apply h.reduce (show 0 ≤ 1+s by positivity)
  intro n
  have t := (read_signs (x n) (y n) (offset s n)).2
  rw [abs_of_nonneg (by unfold offset; positivity)] at t
  rw [abs_of_nonneg (by unfold sample; positivity)]
  exact (mul_le_mul_of_nonneg_right (large p n).2 (norm_nonneg _)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (t.trans (le_abs_self _)) (by positivity))

end ClockFlow.Support
