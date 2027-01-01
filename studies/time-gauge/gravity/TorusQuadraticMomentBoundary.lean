import TorusQuadraticMomentGrowth

/-! # Matrix elements of errors confined to high occupations -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

/-- Only occupations strictly above n. No cutoff in the number of sites. -/
def numberTail (n : ℕ) (x : Space) : Space :=
  ⟨fun μ => if μ.card ≤ n then 0 else x μ,memℓp_gen (by
    have h : Summable (fun μ : AllOcc => ‖if μ.card ≤ n then (0:ℂ) else x μ‖^2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun μ => ?_)
        (fock_mass x).summable
      split <;> simp
    simpa using h)⟩

theorem numberTail_apply (n : ℕ) (x : Space) (μ : AllOcc) :
    numberTail n x μ = if μ.card ≤ n then 0 else x μ := rfl

theorem numberTail_sub (n : ℕ) (x : Space) : ParticleCap (x - numberTail n x) n := by
  intro μ hm
  by_contra h
  apply hm
  rw [lp.coeFn_sub,Pi.sub_apply,numberTail_apply,if_neg h,sub_self]

theorem numberTail_le (hn : n ≤ N) (x : Space) :
    ((n:ℝ)+1) * ‖numberTail n x‖ ≤ ‖W N x‖ := by
  refine W_tail hn (fun μ => ?_) (fun μ hm => ?_)
  · rw [numberTail_apply]
    split <;> simp
  · rw [numberTail_apply,if_pos hm.le]

theorem numberTail_evolve (s c : ℝ) (A : Finset Site) (hn : n ≤ N) (hr : |r| ≤ a)
    (ht : |t| ≤ a) (hx : ParticleCap x d) :
    ((n:ℝ)+1) * ‖numberTail n ((corePath s c A N).evolve 1 r t x)‖ ≤
      exp (momentRate s c A a * |t-r|) * (((d:ℝ)+1) * ‖x‖) :=
  (numberTail_le hn _).trans ((W_time s c A N hr ht x).trans
    (mul_le_mul_of_nonneg_left (W_cap N hx) (Real.exp_pos _).le))

variable {F : Space →L[ℂ] Space}

theorem boundary_inner (hf : ∀ v : Space, ParticleCap v n → F v = 0)
    (hg : ∀ v : Space, ParticleCap v n → F.adjoint v = 0) (x y : Space) :
    ⟪x,F y⟫_ℂ = ⟪numberTail n x,F (numberTail n y)⟫_ℂ := by
  have h₁ := hf _ (numberTail_sub n y)
  have h₂ := hg _ (numberTail_sub n x)
  rw [map_sub,sub_eq_zero] at h₁ h₂
  rw [← ContinuousLinearMap.adjoint_inner_left,h₂,ContinuousLinearMap.adjoint_inner_left,h₁]

/-- Two inverse powers of n+1 in a matrix element. It is enough for the
error and its adjoint to vanish on all vectors capped at n. -/
theorem W_boundary (hn : n ≤ N) (hf : ∀ v : Space, ParticleCap v n → F v = 0)
    (hg : ∀ v : Space, ParticleCap v n → F.adjoint v = 0) (x y : Space) :
    ((n:ℝ)+1)^2 * ‖⟪x,F y⟫_ℂ‖ ≤ ‖F‖ * ‖W N x‖ * ‖W N y‖ := by
  rw [boundary_inner hf hg]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)))
    (sq_nonneg ((n:ℝ)+1))).trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul (numberTail_le hn x)
    (numberTail_le hn y) (by positivity) (norm_nonneg _)) (norm_nonneg F)
  linarith only [h]

theorem W_boundary_evolve (s c : ℝ) (A : Finset Site) (hn : n ≤ N)
    (hf : ∀ v : Space, ParticleCap v n → F v = 0)
    (hg : ∀ v : Space, ParticleCap v n → F.adjoint v = 0)
    (hr : |r| ≤ a) (ht : |t| ≤ a) (x y : Space) :
    ((n:ℝ)+1)^2 * ‖⟪(corePath s c A N).evolve 1 r t x,
      F ((corePath s c A N).evolve 1 r t y)⟫_ℂ‖ ≤
        ‖F‖ * exp (2 * momentRate s c A a * |t-r|) * ‖W N x‖ * ‖W N y‖ := by
  refine (W_boundary hn hf hg _ _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (W_time s c A N hr ht x) (norm_nonneg _))
    (W_time s c A N hr ht y) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show 2 * momentRate s c A a * |t-r| =
    momentRate s c A a * |t-r| + momentRate s c A a * |t-r| by ring,Real.exp_add]
  ring

#print axioms numberTail_evolve
#print axioms W_boundary
#print axioms W_boundary_evolve
end ADM.Quantum.Osgood.Quadratic
