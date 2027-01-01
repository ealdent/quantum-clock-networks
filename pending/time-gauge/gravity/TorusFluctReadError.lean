import TorusFluctReadSeparation

/-! # Explicit amplification at noisy limiting entries -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

def noiseGain (a T : ℝ) := (Real.sqrt 2 + 12*(|a| * (1+Real.exp (3*T)))) / floorP a T ^ 3

theorem noiseGain_pos (a T : ℝ) : 0 < noiseGain a T := by
  have := floorP_pos a T
  unfold noiseGain
  positivity

theorem cubic_diff_two (hx : |s| ≤ 2) (hy : |t| ≤ 2) : |s^3-t^3| ≤ 12 * |s-t| := by
  have h := cubic_diff (s:=s/2) (t:=t/2)
    (by rw [abs_div]; norm_num; linarith) (by rw [abs_div]; norm_num; linarith)
  rw [show (s/2)^3 - (t/2)^3 = (s^3-t^3)/8 by ring,
    show s/2-t/2 = (s-t)/2 by ring,abs_div,abs_div] at h
  norm_num at h
  linarith

theorem recover_error {x : ℝ × ℝ} (a : ℝ) (ht : |t| ≤ T)
    (hx : dist x (entries (solution a) t) ≤ min 1 (floorP a T)) :
    floorP a T ≤ x.1 ∧
    |recover x - elapsed a t| ≤ noiseGain a T * dist x (entries (solution a) t) := by
  let y := entries (solution a) t
  have hp : |x.1-y.1| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hq : |x.2-y.2| ≤ dist x y := by rw [Prod.dist_eq,← Real.dist_eq]; exact le_max_right _ _
  have h₀ : 2 * floorP a T ≤ y.1 := floorP_limit a ht
  have hy : |y.1| ≤ 1 := (Complex.abs_re_le_norm _).trans (solution_bound a 0 0 t)
  have hξ := le_min_iff.mp hx
  have h₁ := abs_le.mp (hp.trans hξ.2)
  have h₂ := abs_le.mp (hp.trans hξ.1)
  have px : floorP a T ≤ x.1 := by linarith only [h₁,h₀]
  have px' : |x.1| ≤ 2 := by rw [abs_le] at hy ⊢; constructor <;> linarith only [h₂,hy]
  have hx' := (floorP_pos a T).trans_le px
  have hxy : |y.1^3-x.1^3| ≤ 12 * dist x y := by
    rw [abs_sub_comm]
    exact (cubic_diff_two px' (by linarith only [hy])).trans (by gcongr)
  have hd : |elapsed a t| ≤ |a| * (1 + Real.exp (3*T)) := by
    have hu : |1 - Real.exp (-(3*t))| ≤ 1 + Real.exp (3*T) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one,abs_of_pos (Real.exp_pos _)]
      exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1]))
    rw [elapsed,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (div_le_self (by positivity) (by norm_num)).trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  have he : Real.sqrt 2 * y.2 = elapsed a t * y.1^3 := solution_relation a t
  refine ⟨px,?_⟩
  rw [show recover x - elapsed a t =
      (Real.sqrt 2 * (x.2-y.2) + elapsed a t * (y.1^3-x.1^3))/x.1^3 by
        rw [recover,div_sub' (by positivity : x.1^3 ≠ 0),mul_sub,mul_sub,he]; ring,
    abs_div,abs_of_pos (by positivity : 0 < x.1^3),noiseGain,div_mul_eq_mul_div]
  have := floorP_pos a T
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < Real.sqrt 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ Real.sqrt 2))
    (mul_le_mul hd hxy (abs_nonneg _) (by positivity))).trans_eq (by dsimp [y]; ring)

#print axioms cubic_diff_two
#print axioms recover_error

end ADM.Quantum.Osgood.Fluct
