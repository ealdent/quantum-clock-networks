import GowdyCrossNoetherSine

/-! # A nonlinear vacuum family whose spatial mean turns around

At arbitrary positive s, the sine family is momentarily at rest. Both
Noether charges vanish for all times. The logarithmic acceleration at
s equals −A²/2. Distinct nearby orbit areas give the same mean reading
on opposite sides of the critical slice.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Noether.Sine
open Real Canonical Set Filter
open scoped Topology
set_option maxHeartbeats 1050000
set_option maxRecDepth 3200

variable (A : ℝ) {s t L : ℝ}

theorem charges_zero (hs : 0 < s) (ht : 0 < t) :
    J (φ A s) (ψ A s) t = 0 ∧ N (φ A s) (ψ A s) t = 0 := by
  rw [J_conserved (smooth_φ A hs) (smooth_ψ A hs) (waves A hs)
      (periodic_φ A hs) (periodic_ψ A hs) hs ht,
    N_conserved (smooth_φ A hs) (smooth_ψ A hs) (waves A hs)
      (periodic_φ A hs) (periodic_ψ A hs) hs ht,J_eq,N_eq]
  simp only [fun x => (initial_φ A hs x).2.1,fun x => (initial_ψ A hs x).2.1,
    mul_zero,zero_mul,sub_zero,intervalIntegral.integral_zero,and_self]

theorem mean_zero (hs : 0 < s) :
    logMean (φ A s) (log s) = 0 ∧ deriv (logMean (φ A s)) (log s) = 0 := by
  rw [(mean_rate (smooth_φ A hs) _).deriv,logMean,exp_log hs]
  simp only [circle,momentum,fun x => (initial_φ A hs x).1,fun x => (initial_φ A hs x).2.1,
    mul_zero,intervalIntegral.integral_zero,zero_div,and_self]

private theorem integral_cos_square : (∫ x in 0..2*π, cos x^2) = π := by
  have hd (x : ℝ) : HasDerivAt (fun y => (sin y * cos y + y) / 2) (cos x ^ 2) x := by
    refine ((((hasDerivAt_sin x).mul (hasDerivAt_cos x)).add
      (hasDerivAt_id' x)).div_const 2).congr_deriv ?_
    nlinarith [sin_sq_add_cos_sq x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_cos.pow 2).intervalIntegrable _ _),sin_two_pi,sin_zero]
  ring

theorem acceleration (hs : 0 < s) :
    deriv (deriv (logMean (φ A s))) (log s) = -(A^2)/2 := by
  rw [acceleration_eq (smooth_φ A hs) (waves A hs) (periodic_φ A hs) hs]
  have hi (x : ℝ) :
      weight (φ A s) (s,x) * (dt (ψ A s) (s,x)^2 - dx (ψ A s) (s,x)^2) =
        (-(A^2)/s^2) * cos x^2 := by
    rw [weight,(initial_φ A hs x).1,(initial_ψ A hs x).2.1,(initial_ψ A hs x).2.2,
      mul_zero,exp_zero]
    dsimp only
    ring
  simp_rw [hi]
  rw [intervalIntegral.integral_const_mul,integral_cos_square]
  have hπ := pi_pos
  field_simp

theorem no_free_neighborhood (hA : A ≠ 0) (hs : 0 < s) (q p : ℝ) :
    ¬(logMean (φ A s) =ᶠ[𝓝 (log s)] fun b => q + b*p) := by
  refine no_affine_at ?_ q p
  rw [acceleration A hs]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hA)) (by norm_num)

theorem not_free (hA : A ≠ 0) (hs : 0 < s) : ¬FreeMean (φ A s) := by
  rintro ⟨q,p,hp⟩
  exact no_free_neighborhood A hA hs q p (Eventually.of_forall hp)

theorem repeats (hA : A ≠ 0) (hs : 0 < s) : Repeats (logMean (φ A s)) (log s) := by
  refine repeated_readings (smooth_φ A hs) (waves A hs) (periodic_φ A hs)
    (mean_zero A hs).2 ?_
  rw [acceleration A hs]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hA)) (by norm_num)

theorem area_collision (hA : A ≠ 0) (hL : 0 < L) (hs : 0 < s) (c x : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a ∈ Ioo (log s - δ) (log s), ∃ b ∈ Ioo (log s) (log s + δ),
      logMean (φ A s) a = logMean (φ A s) b ∧ logMean (φ A s) a < 0 ∧
      Scale.area L (φ A s) (ψ A s) (γ A s c) (exp a,x) < L*s ∧
      L*s < Scale.area L (φ A s) (ψ A s) (γ A s c) (exp b,x) := by
  obtain ⟨a,ha,b,hb,he,hl⟩ := repeats A hA hs δ hδ
  rw [(mean_zero A hs).1] at hl
  refine ⟨a,ha,b,hb,he,hl,?_⟩
  have h₁ := exp_strictMono ha.2
  have h₂ := exp_strictMono hb.1
  rw [exp_log hs] at h₁ h₂
  rw [Scale.area_eq hL _ _ _ (exp a,x) (exp_pos a),
    Scale.area_eq hL _ _ _ (exp b,x) (exp_pos b)]
  exact ⟨mul_lt_mul_of_pos_left h₁ hL,mul_lt_mul_of_pos_left h₂ hL⟩

/-- A fixed representative with unit physical area on the turning slice. -/
theorem unit_example :
    ∃ f h g : Field, Smooth2 f ∧ Smooth2 h ∧ Periodic f ∧ Periodic h ∧
      Completion 1 f h g ∧ Riem f h g 0 1 2 3 (1,0) ≠ 0 ∧
      (∀ x : ℝ, f (1,x) = 0 ∧ dt f (1,x) = 0 ∧ h (1,x) = sin x ∧ dt h (1,x) = 0) ∧
      (∀ t : ℝ, 0 < t → J f h t = 0 ∧ N f h t = 0) ∧
      deriv (logMean f) 0 = 0 ∧ deriv (deriv (logMean f)) 0 = -1/2 ∧
      ¬FreeMean f ∧ Repeats (logMean f) 0 := by
  refine ⟨φ 1 1,ψ 1 1,γ 1 1 0,smooth_φ 1 one_pos,smooth_ψ 1 one_pos,
    periodic_φ 1 one_pos,periodic_ψ 1 one_pos,completion 1 one_pos one_pos 0,
    mixed 1 one_ne_zero one_pos 0,?_,fun _ ht => charges_zero 1 one_pos ht,?_,?_,
    not_free 1 one_ne_zero one_pos,?_⟩
  · intro x
    have hf := initial_φ 1 one_pos x
    have hh := initial_ψ 1 one_pos x
    exact ⟨hf.1,hf.2.1,hh.1.trans (one_mul _),hh.2.1⟩
  · simpa only [log_one] using (mean_zero 1 one_pos).2
  · simpa only [log_one,one_pow] using acceleration 1 one_pos
  · simpa only [log_one] using repeats 1 one_ne_zero one_pos

#print axioms charges_zero
#print axioms mean_zero
#print axioms acceleration
#print axioms no_free_neighborhood
#print axioms not_free
#print axioms repeats
#print axioms area_collision
#print axioms unit_example
end ADM.Gowdy.Cross.Noether.Sine
