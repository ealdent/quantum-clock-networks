import ModularTime.AreaReadDecision

/-! Exact angular optimum at every interior energy and at the
uniform endpoint. The amplitude is with respect to normalized angle. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set
set_option maxHeartbeats 1300000

def amplitude (a t : ℝ) := profile a t / √(mass a)

def Feasible (s : ℝ) (b : ℝ → ℝ) : Prop :=
  Continuous b ∧ (∀ t, 0 ≤ b t) ∧ (∫ t, b t^2 ∂circle) = 1 ∧
    (∫ t, t^2*b t^2 ∂circle) ≤ s^2

def score (b : ℝ → ℝ) := (∫ t, b t ∂circle)^2

variable {a s : ℝ} {b : ℝ → ℝ}

theorem amplitude_feasible (ha : 0 < a) :
    Feasible (width a) (amplitude a) := by
  have hp := mass_pos ha
  refine ⟨(profile_cont ha).div_const _,fun t =>
    div_nonneg (one_div_pos.mpr (quad_pos ha t)).le (sqrt_nonneg _),?_,?_⟩
  · simp only [amplitude,div_pow,sq_sqrt hp.le,integral_div,profile_mass ha,div_self hp.ne']
  simp only [amplitude,div_pow,sq_sqrt hp.le,← mul_div_assoc,integral_div,profile_moment ha]
  rw [width_square ha,sub_div,mul_div_cancel_right₀ _ hp.ne']

theorem score_amplitude (ha : 0 < a) : score (amplitude a) = peak a := by
  unfold score amplitude
  rw [integral_div,profile_area ha,div_pow,sq_sqrt (mass_pos ha).le,peak]

theorem score_bound (hb : Feasible s b) (ha : 0 < a) :
    score b ≤ (a^2+s^2)*mean a := by
  have hd : 0 < ∫ t, 1/quad a t ∂circle := (profile_area ha).symm ▸ mean_pos ha
  exact (weighted_square hb.1 (quad_cont a) (quad_pos ha) hd).trans
    (integrate_test (hb.1.pow 2) hb.2.2.1 hb.2.2.2 ha)

theorem score_tangent (hb : Feasible s b) (hs : 0 < s) (ha : 0 < a) :
    score b ≤ tangent a s :=
  (score_bound hb (mul_pos ha (div_pos hs (width_pos ha)))).trans (test_tangent ha hs)

theorem score_maximum (ha : 0 < a) :
    IsGreatest {y | ∃ b, Feasible (width a) b ∧ score b = y} (peak a) := by
  refine ⟨⟨amplitude a,amplitude_feasible ha,score_amplitude ha⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact (score_bound hb ha).trans_eq (peak_eq ha).symm

theorem interior_maximum (hs : s ∈ Ioo (0:ℝ) full) :
    ∃ a : ℝ, 0 < a ∧ width a = s ∧
      IsGreatest {y | ∃ b, Feasible s b ∧ score b = y} (peak a) := by
  obtain ⟨a,ha,rfl⟩ := exists_width hs
  exact ⟨a,ha,rfl,score_maximum ha⟩

theorem high_maximum (hs : full ≤ s) :
    IsGreatest {y | ∃ b, Feasible s b ∧ score b = y} 1 := by
  have hh := pow_le_pow_left₀ full_pos.le hs 2
  rw [full_sq] at hh
  refine ⟨⟨fun _ => 1,⟨continuous_const,fun _ => zero_le_one,by simp,?_⟩,by simp [score]⟩,?_⟩
  · simpa [circle_variance] using hh
  rintro _ ⟨b,hb,rfl⟩
  exact (square_average (circle_int hb.1) (circle_int (hb.1.pow 2))).trans_eq hb.2.2.1

end ModularTime.Gowdy.HistoryReader.Read
