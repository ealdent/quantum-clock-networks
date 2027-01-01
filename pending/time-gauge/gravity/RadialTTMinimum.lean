import RadialTTRigidity

/-! # Existence and uniqueness for the cutoff Dirichlet principle -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

def solution (k a b r : ℝ) := (b/U k a) * U k r

theorem value (hk : 0 < k) (ha : 0 < a) (b : ℝ) : solution k a b a = b :=
  div_mul_cancel₀ _ (U_pos hk ha).ne'

theorem solves_rate (k a b r : ℝ) :
    HasDerivAt (solution k a b) ((b/U k a)*dU k r) r :=
  (rate k r).const_mul _

theorem smooth (k a b : ℝ) : Smooth (solution k a b) where
  diff r _ := (solves_rate k a b r).differentiableAt
  cont r _ := by
    rw [show deriv (solution k a b) = fun r => (b/U k a)*dU k r from
      funext fun x => (solves_rate k a b x).deriv]
    exact (accel k r).continuousAt.const_mul _

theorem sharp_finite (hk : 0 < k) (ha : 0 < a) (b : ℝ) (hr : 0 < r) :
    action k a (solution k a b) r =
      coefficient k a*b^2 - boundary k (solution k a b) r := by
  have e (s : ℝ) (hs : 0 < s) : HasDerivAt (cost k a (solution k a b)) 0 s := by
    have hz : defect k (solution k a b) s = 0 := by
      rw [defect,(solves_rate k a b s).deriv,radial_law hk hs,solution]
      ring
    simpa only [hz] using cost_rate hk ha (smooth k a b) hs
  have h : DifferentiableOn ℝ (cost k a (solution k a b)) (Ioi 0) :=
    fun s hs => (e s hs).differentiableAt.differentiableWithinAt
  have u := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi h
    (fun _ hx => (e _ hx).deriv) hr ha
  rw [cost_start,boundary,value hk ha] at u
  exact eq_sub_of_add_eq u

theorem attained (hk : 0 < k) (ha : 0 < a) (b : ℝ) :
    Tendsto (action k a (solution k a b)) atTop (𝓝 (coefficient k a*b^2)) := by
  have u : Tendsto (solution k a b) atTop (𝓝 0) := by
    have e := (decays hk).const_mul (b / U k a)
    rwa [mul_zero] at e
  have c : Tendsto (coefficient k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hk)))
  have e := (c.mul (u.pow 2)).const_sub (coefficient k a*b^2)
  rw [zero_mul,sub_zero] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using (sharp_finite hk ha b hr).symm

theorem dirichlet_principle (hk : 0 < k) (ha : 0 < a) (b : ℝ) :
    solution k a b a = b ∧
    Tendsto (action k a (solution k a b)) atTop (𝓝 (coefficient k a*b^2)) ∧
    ∀ (f : ℝ → ℝ) (L : ℝ), Smooth f → f a = b → Tendsto (action k a f) atTop (𝓝 L) →
      coefficient k a*b^2 ≤ L ∧
      (L = coefficient k a*b^2 → EqOn f (solution k a b) (Ici a)) := by
  refine ⟨value hk ha b,attained hk ha b,?_⟩
  rintro f L h rfl hl
  refine ⟨lower_bound hk ha h hl,?_⟩
  rintro rfl r hr
  exact unique_minimizer hk ha h hl hr

#print axioms sharp_finite
#print axioms attained
#print axioms dirichlet_principle

end ADM.Quantum.HJ.RadialTT
