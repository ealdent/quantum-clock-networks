import ClockFlow.ErrorWindows

/-! A one-sided slope inequality converts a measured spike to an
integrated charge. It costs a cube of its height, even without a
two-sided Lipschitz bound. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}
open MeasureTheory
variable {D : ℝ} {H : ℝ → ℝ}

structure Size (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/1000

theorem Size.cube (s : Size r) : r^3 ≤ r^2 := by
  nlinarith [mul_le_mul_of_nonneg_right (by linarith [s.small] : r ≤ 1) (sq_nonneg r)]

theorem Size.box (s : Size r) (m : x ∈ Set.Icc (0:ℝ) 4) : box x (r^3) ⊆ domain := by
  have h : r^3 ≤ 1 := s.cube.trans (by nlinarith [s.pos,s.small])
  rintro y ⟨l,b⟩
  exact ⟨by linarith [m.1],by linarith [m.2]⟩

structure Spike (H E : ℝ → ℝ) : Prop where
  side : ∀ x y, x ≤ y → E x-E y ≤ 2*(y-x)
  pay : ∀ x, (E x)^2 ≤ H x

variable {E : ℝ → ℝ} {v : ℝ}

theorem Budget.floor (b : Budget r H) (x d t : ℝ)
    (l : x-d ≤ y) (p : y+v ≤ x+d) (q : 0 ≤ v)
    (h : ∀ z, y ≤ z → z ≤ y+v → t ≤ H z) :
    v*t ≤ charge H x d := by
  have left : y ≤ y+v := by linarith
  have o := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => t)
    left intervalIntegrable_const (b.cont.intervalIntegrable y (y+v))
    (fun z m => h z m.1 m.2)
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at o
  unfold charge box
  rw [← intervalIntegral.integral_of_le (by linarith : x-d ≤ x+d)]
  exact o.trans (intervalIntegral.integral_mono_interval l left p
    (Filter.Eventually.of_forall b.pos) (b.cont.intervalIntegrable _ _))

theorem Spike.toll (j : Spike H E) (b : Budget r H) (hp : 0 ≤ v)
    (k : v ≤ r^3) (w : v ≤ |E x|) :
    v^3 ≤ 16*charge H x (r^3) := by
  have l : v^3 = 16*(v/4*(v/2)^2) := by ring
  rw [l]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_abs.mp w with c|c
  · apply b.floor (y := x) _ _ _ (by linarith) (by linarith) (by linarith)
    intro z a d
    apply le_trans _ (j.pay z)
    exact pow_le_pow_left₀ (by positivity) (by linarith [j.side x z a]) _
  · apply b.floor (y := x-v/4) _ _ _ (by linarith) (by linarith) (by linarith)
    intro z a d
    apply le_trans _ (j.pay z)
    rw [← neg_sq (E z)]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [j.side z x (by linarith)]) _

theorem Spike.local_charge (j : Spike H E) (s : Size r) (b : Budget r H)
    (m : x ∈ Set.Icc (0:ℝ) 4) :
    |E x|^3 ≤ 16*charge H x (r^3) := by
  apply j.toll b (abs_nonneg _) _ le_rfl
  by_contra! v
  have p := s.pos
  have a := j.toll b (by positivity : 0 ≤ r^3) le_rfl v.le
  have k : charge H x (r^3) ≤ r^10 := b.inside (s.box m)
  have d : 16*r^10 < (r^3)^3 := by
    linarith [mul_lt_mul_of_pos_right (by linarith [s.small] : 16*r < 1)
      (by positivity : 0 < r^9)]
  linarith

end ClockFlow.Golden
