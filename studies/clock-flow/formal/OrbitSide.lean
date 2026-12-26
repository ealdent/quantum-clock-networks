import ClockFlow.Filters

/-! Identify the weakly closed spans through arbitrary continuous real
linear detectors. Only the differential equations for damped orbits enter. -/
noncomputable section
namespace ClockFlow.Laplace
open Real Filter Topology Support
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {φ : E →L[ℝ] ℝ}

structure Orbit (L : Bank E) (φ : E →L[ℝ] ℝ) (F : E → ℝ → ℝ) : Prop where
  cont : ∀ y, Continuous (F y)
  bound : ∀ y, ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → |F y t| ≤ C * exp (0*t)
  read : ∀ y, F y 0 = φ y
  step : ∀ y t, F (L.U y) t = F y t - 4*F (L.R 0 y) t
  ode : ∀ n y t, HasDerivAt (F (L.R n y)) (sample 0 n*F (L.R n y) t-F y t) t

variable {L : Bank E} {F : E → ℝ → ℝ} (d : Orbit L φ F)
include d

theorem damped_eq (n : ℕ) (x : E) :
    (∫ y in (0:ℝ)..1, y^n*density 0 (F x) y) = φ (L.R n x) := by
  obtain ⟨_,p,v⟩ := d.bound x
  obtain ⟨_,b,u⟩ := d.bound (L.R n x)
  rw [static_moment n (d.cont _) p v (d.ode n x) b u,d.read]

theorem flat (h : L.Blind φ x) (t : ℝ) (ht : 0 ≤ t) : F x t = 0 := by
  obtain ⟨_,p,v⟩ := d.bound x
  have g : Support.Moments (density 0 (F x)) 0 (exp (-t)/2) := by
    intro n
    rw [damped_eq d n]
    have k : φ (L.R n x) = 0 := L.all h n 0
    rw [k,abs_zero,zero_mul]
  have m := g.vanish (regular (d.cont _) p v) (by positivity)
    (exp (-t)) ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩ (by linarith [exp_pos (-t)])
  simpa [density,(exp_pos (-t)).ne'] using m

theorem zero_read (h : ∀ t, 0 ≤ t → F x t = 0) : φ (L.R 0 x) = 0 := by
  rw [← damped_eq d 0 x]
  have z : Set.EqOn (fun y : ℝ => y^0*density 0 (F x) y) (fun _ => (0:ℝ)) (Set.uIcc 0 1) := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp only [density,h _ (neg_nonneg.mpr (log_nonpos hy.1 hy.2)),mul_zero]
  rw [intervalIntegral.integral_congr z]
  simp

/-- Propagate the zero from the origin along the resolvent orbit. -/
theorem flat_R (h : ∀ t, 0 ≤ t → F x t = 0) (t : ℝ) (ht : 0 ≤ t) :
    F (L.R 0 x) t = 0 := by
  let g (s : ℝ) := exp (-sample 0 0*s)*F (L.R 0 x) s
  have eq : ∀ s ∈ Set.Icc 0 t, HasDerivAt g 0 s := by
    intro s hs
    have a := d.ode 0 x s
    rw [h s hs.1] at a
    convert (((hasDerivAt_id' s).const_mul (-sample 0 0)).exp.mul a) using 1
    ring
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (show Continuous g by unfold g; have := d.cont (L.R 0 x); fun_prop).continuousOn
    (fun s hs => eq _ ⟨hs.1.le,hs.2.le⟩) intervalIntegrable_const
  simp [g,d.read,zero_read d h] at r
  exact r

theorem detector : L.Blind φ x ↔ ∀ t, 0 ≤ t → F x t = 0 := by
  refine ⟨flat d,?_⟩
  intro h k
  induction k generalizing x with
  | zero => rw [Function.iterate_zero_apply,← d.read]; exact h _ le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro t ht
    rw [d.step,h t ht,flat_R d h t ht,mul_zero,sub_zero]

end ClockFlow.Laplace
