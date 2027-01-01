import HJProbe

/-! # A nonzero pointwise normal limit from polynomial inputs tending to zero -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem H_one_comm (u : Interaction) (Λ : ℝ) (N : R) (b : L) :
    br (H u Λ N) (mult b) = br (gravK N) (mult b) := by
  rw [H_base, br, br, add_mul, mul_add, mult_comm]
  abel

private theorem weak_gamma (N a : R) (p : Poly L) (z : Q) :
    Tendsto (fun k => Poly.ev (region.calculus.value z)
      (Poly.gamma (γ N) (.atom (tag a k)) p)) atTop (𝓝 0) := by
  simp only [γ, ((normal (Interaction.const 0) 0 N).sym z).gamma_value]
  exact weak_momentum a z ((kernel N).A z (region.calculus.grad z p))

theorem H_comm_probe (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) (z : Q) :
    Tendsto (fun k => (br (H u Λ N) (mult (tag a k)) p).val z) atTop (𝓝 0) := by
  obtain ⟨p,q,rfl⟩ := Domain.cases _ p
  simp only [H_one_comm, gravK_mul_wave, Domain.amp]
  simpa only [γ, Complex.ofReal_zero, mul_zero, add_zero] using
    (((cast_tendsto (weak_gamma N a p z)).add
      ((cast_tendsto (weak_gamma N a q z)).const_mul Complex.I)).const_mul (-2:ℂ))

theorem H_two_comm (u : Interaction) (Λ : ℝ) (N f h : R) (p : Wave) (z : Q) :
    (br (br (H u Λ N) (mult (smearedVolume f))) (mult (smearedVolume h)) p).val z =
      (3/4:ℂ) * (region.calculus.value z (smearedVolume (N*f*h)) : ℂ) * p.val z := by
  rw [H_one_comm, gravK_double, LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, mult_apply, normal, gamma_volume, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  ring

theorem residue_eval (N a : R) (p : Wave) (z : Q) :
    (residue N a p).val z =
      (3/8:ℂ) * (region.calculus.value z (smearedVolume (N*a)) : ℂ) * p.val z := by
  rw [residue, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mult_apply, mul_assoc]

/-- The smearing, initial polynomial and configuration are arbitrary.
The same sequence works simultaneously for every normal. -/
theorem H_probe (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) (z : Q) :
    Tendsto (fun k => (H u Λ N (probe a p k)).val z) atTop (𝓝 ((residue N a p).val z)) := by
  apply probe_limit _ _ _ _ _ (fun b => H_comm_probe u Λ N b p z)
  simp only [tag, H_two_comm, residue_eval]
  have h := ((cast_tendsto (weak_twice N a z)).const_mul (3/4:ℂ)).mul_const (p.val z)
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  convert h using 2
  ring

#print axioms H_comm_probe
#print axioms H_two_comm
#print axioms residue_eval
#print axioms H_probe
end ADM.Quantum.HJ.Oscillation
