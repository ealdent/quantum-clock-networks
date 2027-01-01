import ClockFlow.TwoComponents

/-! The forward and backward responses may have different exponential
lengths. Translating the input recenters their common zero interval. -/
noncomputable section
namespace ClockFlow.Directional
open Real Set Support
variable {f : ℝ → ℂ} {l r : ℝ}

def quiet (f : ℝ → ℂ) (l r : ℝ) := ∀ t ∈ Icc (-r) l, f t = 0
def center (l r : ℝ) := (l-r)/2
def radius (l r : ℝ) := (l+r)/2

theorem centered (p : 0 ≤ l) (q : 0 ≤ r) (h : quiet f l r) :
    quiet (fun t => f (center l r+radius l r*t)) 1 1 := by
  intro t ht
  have v := show 0 ≤ radius l r by unfold radius; positivity
  apply h
  have e := mul_le_mul_of_nonneg_left ht.1 v
  have w := mul_le_mul_of_nonneg_left ht.2 v
  unfold center radius at *
  constructor <;> linarith

theorem uncentered (p : 0 < radius l r)
    (h : quiet (fun t => f (center l r+radius l r*t)) 1 1) :
    quiet f l r := by
  intro t ht
  have k : (t-center l r)/radius l r ∈ Icc (-(1:ℝ)) 1 := by
    rw [mem_Icc,le_div_iff₀ p,div_le_iff₀ p]
    unfold center radius
    constructor <;> linarith [ht.1,ht.2]
  simpa [mul_div_cancel₀ _ p.ne'] using h _ k

theorem front {f : ℝ → ℝ} {m : ℕ → ℝ} (p : Smoothed 0 f m) (h : Fast m) :
    ∀ t ∈ Icc (0:ℝ) 1, f t = 0 :=
  p.vanish h

structure Detect (f : ℝ → ℂ) (g : ℕ → ℂ) : Prop where
  re : Smoothed 0 (fun t => (f t).re) (fun n => (g n).re)
  im : Smoothed 0 (fun t => (f t).im) (fun n => (g n).im)

theorem Detect.blank {g : ℕ → ℂ} (p : Detect f g) (h : Fast (fun n => ‖g n‖))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = 0 := by
  apply Complex.ext
  · exact front p.re (h.reduce zero_le_one (fun n => by
      rw [one_mul,abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)) t ht
  exact front p.im (h.reduce zero_le_one (fun n => by
    rw [one_mul,abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_im_le_norm _)) t ht

theorem measured {g k : ℕ → ℂ} (start : f 0 = 0)
    (a : 0 < l → Detect (fun t => f (l*t)) g ∧ Fast (fun n => ‖g n‖))
    (b : 0 < r → Detect (fun t => f (-r*t)) k ∧ Fast (fun n => ‖k n‖)) :
    quiet f l r := by
  intro x hx
  rcases lt_trichotomy x 0 with j|j|j
  · have v : 0 < r := by linarith [hx.1]
    obtain ⟨u,t⟩ := b v
    have w := u.blank t (-x/r) ⟨div_nonneg (neg_nonneg.mpr j.le) v.le,
      (div_le_one v).mpr (by linarith [hx.1])⟩
    simpa [neg_mul,neg_div,mul_div_cancel₀ _ v.ne'] using w
  · rwa [j]
  have v := j.trans_le hx.2
  obtain ⟨u,t⟩ := a v
  simpa [mul_div_cancel₀ _ v.ne'] using u.blank t (x/l)
    ⟨div_nonneg j.le v.le,(div_le_one v).mpr hx.2⟩

end ClockFlow.Directional
