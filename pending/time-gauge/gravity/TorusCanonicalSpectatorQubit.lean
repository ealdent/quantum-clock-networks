import TorusCanonicalSpectatorTransition

/-! # Exact qubit statistics in the vacuum and one-graviton sector -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot} (F : Line q d ν)

theorem line_flow (η : ℝ) : Fock.flow η F.vector = phase (-(ν * η)) • F.vector := by
  have hn : ¬Fock.HasZero {(Fock.code F.mode)} := by
    rintro ⟨k,hk,hz⟩
    rw [Multiset.mem_singleton.mp hk,Fock.code.symm_apply_apply] at hz
    exact F.allowed hz
  have h := Fock.Line.atom_flow hn η
  have he : Fock.total {Fock.code F.mode} = ν := by
    simp only [Fock.total,Multiset.map_singleton,Multiset.sum_singleton,
      Fock.code.symm_apply_apply,F.freq]
  rw [he] at h
  exact h

/-- Equal occupation weights with variable relative phase. -/
def balanced (z : ℂ) : Fock.Space := ((Real.sqrt 2 : ℂ)⁻¹) • (embed ground + z • F.vector)

private theorem normalize (v w : Fock.Space) :
    ⟪((Real.sqrt 2 : ℂ)⁻¹) • v,((Real.sqrt 2 : ℂ)⁻¹) • w⟫_ℂ = (2:ℂ)⁻¹ * ⟪v,w⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    ← mul_assoc,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem mul_conj_eq {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem balanced_inner (z w : ℂ) :
    ⟪balanced F z,balanced F w⟫_ℂ = (1 + conj z * w)/2 := by
  have h₁ : ⟪F.vector,embed ground⟫_ℂ = 0 := Fock.one_ground F.allowed
  have h₂ : ⟪embed ground,F.vector⟫_ℂ = 0 := by rw [← inner_conj_symm,h₁,map_zero]
  rw [balanced,balanced,normalize,inner_add_left,inner_add_right,inner_add_right,
    inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
    h₁,h₂,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,Fock.ground_norm,F.unit]
  simp only [one_pow,RCLike.ofReal_one]
  ring

theorem balanced_unit {z : ℂ} (hz : ‖z‖ = 1) : ‖balanced F z‖ = 1 := by
  have h := balanced_inner F z z
  rw [mul_conj_eq hz,inner_self_eq_norm_sq_to_K] at h
  have hs : (‖balanced F z‖:ℝ)^2 = 1 := by
    change ((‖balanced F z‖:ℝ) : ℂ)^2 = _ at h
    have hh : (↑‖balanced F z‖:ℂ)^2 = 1 := h.trans (by norm_num)
    exact_mod_cast hh
  nlinarith [norm_nonneg (balanced F z)]

theorem balanced_pair {z : ℂ} (hz : ‖z‖ = 1) :
    ⟪balanced F z,balanced F (-z)⟫_ℂ = 0 := by
  rw [balanced_inner,mul_neg,mul_conj_eq hz]
  norm_num

theorem balanced_flow (z : ℂ) (η : ℝ) :
    Fock.flow η (balanced F z) = balanced F (z * phase (-(ν * η))) := by
  rw [balanced,map_smul,map_add,map_smul,(Fock.ground_fixed η 0).1,line_flow,smul_smul]
  rfl

/-- The diagonal contribution equals the time-independent incoherent mixture. -/
def center (B : Device) : ℝ :=
  (mean (embed ground) B + mean F.vector B)/2

theorem balanced_mean {B : Device} (hs : IsSelfAdjoint B) {z : ℂ} (hz : ‖z‖ = 1) :
    mean (balanced F z) B = center F B + (conj z * transition F B).re := by
  have h₁ : ⟪embed ground,B F.vector⟫_ℂ = conj (transition F B) := by
    rw [transition,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,hs]
  have he : ⟪balanced F z,B (balanced F z)⟫_ℂ =
      (2:ℂ)⁻¹ * (⟪embed ground,B (embed ground)⟫_ℂ + ⟪F.vector,B F.vector⟫_ℂ +
        (conj z * transition F B + conj (conj z * transition F B))) := by
    rw [balanced,map_smul,normalize,map_add,map_smul,inner_add_left,
      inner_add_right,inner_add_right,inner_smul_left,inner_smul_left,
      inner_smul_right,inner_smul_right,h₁,← mul_assoc (conj z) z,mul_conj_eq hz]
    rw [map_mul,starRingEnd_self_apply,transition]
    ring
  rw [mean_eq,he,center,mean_eq,mean_eq]
  generalize ⟪embed ground,B (embed ground)⟫_ℂ = u
  generalize ⟪F.vector,B F.vector⟫_ℂ = v
  generalize conj z * transition F B = w
  norm_num [Complex.mul_re,Complex.inv_re,Complex.inv_im]
  ring

#print axioms line_flow
#print axioms balanced_inner
#print axioms balanced_unit
#print axioms balanced_pair
#print axioms balanced_flow
#print axioms balanced_mean

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
