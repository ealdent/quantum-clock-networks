import TensorFormStanding

/-! # Equal damping for the two signs of the actual Chern Hessian -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {p : Lattice} {A : Tensor ℝ} {z : ℂ}

theorem helical (hz : 0 ≤ z.re) (hp : p ≠ 0) (ha : TT p A) (r e : ℝ)
    (w : Fields J) :
    response z (helicity p A r e) w =
      symbol z (freq p) * (pairing (helicity p A r e) w:ℂ) :=
  (component hz (freq p)).sub_mem (all_modes hz hp ha r)
    ((component hz (freq p)).smul_mem e (all_modes hz hp (partner_normalized hp ha).1 _)) w

theorem helical_norm (hp : p ≠ 0) (h : TT p A) (r : ℝ) {e : ℝ} (he : e^2 = 1) :
    pairing (helicity p A r e) (helicity p A r e) = pair A A := by
  let B := orthogonalPartner p A
  have u := partner_normalized hp h
  have v := quadratures hp B A r
  have w := pair_symm (mode p A r) (mode p B (r + Real.pi/2))
  have b := w.trans v
  change pairing (mode p A r - e • mode p B (r+Real.pi/2))
    (mode p A r - e • mode p B (r+Real.pi/2)) = _
  have g : pair B B = pair A A := u.2.2
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,b,v,
    mul_zero]
  rw [pairing_mode hp,pairing_mode hp,sub_self,sub_self,Real.cos_zero,g]
  linear_combination pair A A / 2 * he

theorem signs (hp : p ≠ 0) (ha : TT p A) (r : ℝ) {e : ℝ} (he : e^2 = 1) :
    let v := helicity p A r e
    region.hess (flat 0) Chern.label v = (e * (freq p)^3) • v ∧
    response 0 v v = ((freq p ^ 3 * pair A A:ℝ):ℂ) := by
  refine ⟨helicity_eigen hp ha r he,?_⟩
  rw [helical (by simp) hp ha,helical_norm hp ha r he,symbol]
  simp

theorem standing_value (hz : 0 ≤ z.re) (hp : p ≠ 0) (ha : TT p A) (r : ℝ) :
    response z (mode p A r) (mode p A r) = symbol z (freq p) * ((pair A A / 2:ℝ):ℂ) := by
  rw [standing hz hp ha,pairing_mode hp,sub_self,Real.cos_zero,mul_one]

theorem half_wave (hp : p ≠ 0) (ha : TT p A) (r : ℝ) :
    response 0 (mode p A r) (mode p A r) = ((freq p ^ 3 * (pair A A/2):ℝ):ℂ) := by
  rw [standing_value (by simp) hp ha,symbol]
  simp

#print axioms signs
#print axioms standing_value
#print axioms half_wave

end ADM.Quantum.TensorForm
