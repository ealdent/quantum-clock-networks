import GowdyVolumeConvex

/-! # Forward speed bound for a noncommuting split Hamiltonian

The exponential integrating factor cancels precisely the potential part
of the speed derivative. The kinetic part has a fixed sign. -/

noncomputable section
namespace ADM.Gowdy.VolumeSmooth
open Filter Set VolumeProp VolumeConvex
open VolumePhase (μ action)
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open VolumeAccel (mean mean_add mean_scale)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} {T V : E →L[ℂ] E} {x y : ℝ}

theorem weighted_derivative (h : Split A T V) (v : E) (s t : ℝ) :
    HasDerivAt (fun r => Real.exp (-2*r) * μ A v s r)
      (-2 * Real.exp (-2*t) * (mean T (U A s 0 t v) / s^2)) t := by
  have hd := ((hasDerivAt_id' t).const_mul (-2)).exp.mul (h.μ_derivative v s t)
  have he : μ A v s t =
      (mean T (U A s 0 t v) + Real.exp (2*t) * mean V (U A s 0 t v)) / s^2 := by
    change mean (A.C t) _ / s^2 = _
    rw [h.C, mean_add, mean_scale, two_mul t, Real.exp_add, sq (Real.exp t)]
  rw [he] at hd
  convert hd using 1
  ring

theorem weighted_antitone (h : Split A T V) (v : E) (s : ℝ) :
    Antitone (fun t => Real.exp (-2*t) * μ A v s t) := by
  refine antitone_of_deriv_nonpos (fun t => (weighted_derivative h v s t).differentiableAt) ?_
  intro t
  rw [(weighted_derivative h v s t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
    (div_nonneg (h.T_pos _) (sq_nonneg _))

theorem μ_growth (h : Split A T V) (v : E) (s : ℝ) (hxy : x ≤ y) :
    μ A v s y ≤ Real.exp (2*(y-x)) * μ A v s x := by
  have he := weighted_antitone h v s hxy
  change Real.exp (-2*y) * μ A v s y ≤ Real.exp (-2*x) * μ A v s x at he
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_assoc,
    ← Real.exp_add,show 2*y + -2*x = 2*(y-x) by ring] at he
  exact he

#print axioms weighted_derivative
#print axioms weighted_antitone
#print axioms μ_growth

end ADM.Gowdy.VolumeSmooth
