import DeSitterTriadVertex

/-! # A strong position derivative on the paired oscillator vacuum

The norm of the first-order remainder is bounded by h² times the
squared norm of the coefficient. This avoids an unproved domain
assumption for a field operator. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)


namespace Triad
open Operator

inductive Side
  | sin
  | cos

def Side.mode : Side → Weyl.H₂
  | .sin => sine
  | .cos => cosine

def Side.pick : Side → ℝ → ℝ → Weyl.Label
  | .sin, q, p => ⟨q,p,0,0⟩
  | .cos, q, p => ⟨0,0,q,p⟩

theorem Side.unit (b : Side) : ‖b.mode‖ = 1 := by
  cases b
  · exact Ladder.axis_orthonormal.1 (1,0)
  · exact cosine_unit

theorem Side.orthogonal (b : Side) : ⟪b.mode,Weyl.vacuum₂⟫_ℂ = 0 := by
  cases b
  · rw [vacuum_axis]
    exact Ladder.axis_orthonormal.2 (by decide : (1,0) ≠ ((0,0) : ℕ × ℕ))
  · exact perpendicular

theorem Side.ground (b : Side) (q p : ℝ) :
    ⟪Weyl.vacuum₂,Weyl.coherent (b.pick q p)⟫_ℂ = (Real.exp (-(q^2+p^2)/4):ℂ) := by
  cases b <;> simp [Weyl.vacuum₂,Weyl.coherent,Weyl.inner_ket₂,pick,Weyl.vacuum_coefficient]

theorem Side.first (b : Side) (q p : ℝ) :
    ⟪b.mode,Weyl.coherent (b.pick q p)⟫_ℂ =
      delta q p * ⟪Weyl.vacuum₂,Weyl.coherent (b.pick q p)⟫_ℂ := by
  cases b
  · exact sine_coherent _
  · exact cosine_coherent _

def path (b : Side) (q p h : ℝ) : Weyl.H₂ :=
  Weyl.coherent (b.pick (h*q) (h*p))

theorem path_zero (b : Side) (q p : ℝ) : path b q p 0 = Weyl.vacuum₂ := by
  cases b <;> simp [path,Side.pick,Weyl.coherent,Weyl.W_zero,Weyl.vacuum₂]

theorem path_ground (b : Side) (q p h : ℝ) :
    ⟪Weyl.vacuum₂,path b q p h⟫_ℂ = (Real.exp (-(h^2*‖delta q p‖^2)/2):ℂ) := by
  rw [path,b.ground,delta_sq]
  congr 2
  ring

theorem delta_scale (q p h : ℝ) : delta (h*q) (h*p) = (h:ℂ) * delta q p := by
  simp only [delta,Operator.label,Complex.ofReal_mul]
  ring

theorem path_first (b : Side) (q p h : ℝ) :
    ⟪h • (delta q p • b.mode),path b q p h - Weyl.vacuum₂⟫_ℂ =
      ((h^2 * ‖delta q p‖^2 * Real.exp (-(h^2*‖delta q p‖^2)/2):ℝ):ℂ) := by
  have e : ⟪b.mode,path b q p h⟫_ℂ =
      delta (h*q) (h*p) * ⟪Weyl.vacuum₂,path b q p h⟫_ℂ := b.first _ _
  rw [← smul_assoc,Complex.real_smul,inner_smul_left,map_mul,Complex.conj_ofReal,inner_sub_right,b.orthogonal,
    sub_zero,e,path_ground,delta_scale]
  push_cast
  rw [← Complex.conj_mul']
  ring

private theorem residual_le (z : ℝ) (hz : 0 ≤ z) :
    z - 2 * (z * Real.exp (-z/2)) + (1 - 2*Real.exp (-z/2) + 1) ≤ z^2 := by
  have hh := Real.add_one_le_exp (-z/2)
  nlinarith [mul_le_mul_of_nonneg_left hh hz]

theorem remainder (b : Side) (q p h : ℝ) :
    ‖path b q p h - Weyl.vacuum₂ - h • (delta q p • b.mode)‖ ≤ h^2 * ‖delta q p‖^2 := by
  have hu : ‖path b q p h‖ = 1 := coherent_norm _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),path_first,norm_smul,norm_smul,b.unit,mul_one,
    mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_rev,norm_sub_sq (𝕜 := ℂ),Weyl.vacuum₂_norm,
    path_ground,hu]
  simp only [RCLike.re_to_complex,Complex.ofReal_re,one_pow]
  exact residual_le _ (by positivity)

theorem strong (b : Side) (q p : ℝ) :
    HasDerivAt (path b q p) (delta q p • b.mode) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun h : ℝ => ‖h‖ * ‖delta q p‖^2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.mul (continuous_const (y := ‖delta q p‖^2))).tendsto (0:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with h hh
  rw [zero_add,path_zero]
  refine (remainder b q p h).trans ?_
  change ‖h‖ * ‖delta q p‖^2 < ε at hh
  rw [← sq_abs,← Real.norm_eq_abs,pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh.le (norm_nonneg h)).trans_eq (mul_comm _ _)

#print axioms path_first
#print axioms remainder
#print axioms strong
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
