import ClockFlow.PulseSupport

/-! The error energy is of order at most N times t cubed.
Here t is the step between adjacent pulse lengths. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

open MeasureTheory

def mask (a : ℝ) (N : ℕ) (t : ℝ) (p : ℤ × ℤ) :=
  (region a N t p).indicator (fun _ => t^2)

theorem mask_pos (a : ℝ) (N : ℕ) (t : ℝ) (p : ℤ × ℤ) (y : ℝ) :
    0 ≤ mask a N t p y := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem dominate (g : Ratio a) (s : Scale N t) (h : clock a N t x ∈ domain) :
    (clock a N t (x+a)-clock a N t x-a)^2 ≤
      ∑ p ∈ pairs N, mask a N t p (clock a N t x) := by
  have d (p : ℤ × ℤ) (_ : p ∈ pairs N) :=
    mask_pos a N t p (clock a N t x)
  by_cases l : clock a N t (x+a)-clock a N t x-a = 0
  · rw [l,zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg d
  obtain ⟨b,i,m,u,e⟩ := locate g s l
  obtain ⟨p,hp,w⟩ := s.bucket h u e
  apply le_trans _ (single_le_sum d hp)
  rw [mask,Set.indicator_of_mem w,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) b 2

theorem Scale.ceiling (s : Scale N t) (a : ℝ) :
    energy (fun y => ∑ p ∈ pairs N, mask a N t p y) ≤ 240*N*t^3 := by
  have k (p : ℤ × ℤ) (_ : p ∈ pairs N) : IntegrableOn (mask a N t p) domain :=
    (integrableOn_const (by rw [show domain = Set.Ioc (-1:ℝ) 5 from rfl,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator (measurable _ _ _ _)
  rw [energy,integral_finset_sum (pairs N) k]
  have l (p : ℤ × ℤ) (_ : p ∈ pairs N) : (∫ y in domain, mask a N t p y) ≤ 8*t^3 := by
    rw [mask,setIntegral_indicator (measurable _ _ _ _),setIntegral_const,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (s.cover a p) (sq_nonneg t)]
  apply (sum_le_sum l).trans
  rw [sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right s.count (pow_nonneg s.pos.le 3)]

def shifted (f : ℝ ≃o ℝ) (d y : ℝ) := f (f.symm y+d)

theorem low_energy (g : Ratio a) (s : Scale N t) (f : ℝ ≃o ℝ)
    (e : ∀ x, f x = clock a N t x) :
    energy (fun y => (shifted f a y-y-a)^2) ≤ 240*N*t^3 := by
  have h (p : ℤ × ℤ) (_ : p ∈ pairs N) : IntegrableOn (mask a N t p) domain :=
    (integrableOn_const (by rw [show domain = Set.Ioc (-1:ℝ) 5 from rfl,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator (measurable _ _ _ _)
  have c : Continuous (shifted f a) :=
    f.continuous.comp (f.symm.continuous.add continuous_const)
  apply le_trans _ (s.ceiling a)
  unfold energy
  apply setIntegral_mono_on (((c.sub continuous_id).sub continuous_const).pow 2).integrableOn_Ioc
    (integrable_finset_sum _ h) measurableSet_Ioc
  intro y v
  obtain ⟨x,rfl⟩ := f.surjective y
  unfold shifted
  rw [f.symm_apply_apply,e,e]
  rw [e] at v
  exact dominate g s v

end ClockFlow.Golden.Waves
