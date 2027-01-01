import TorusCanonicalSpectatorMotion

/-! # Compact family of all pure states in the gravitational qubit -/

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

variable {q : Profile δ'} {d : Slot} (F : Line q d ν) {B : Device}

/-- Both complex amplitudes can vary independently, subject to one normalization. -/
def state (z : ℂ × ℂ) : Fock.Space :=
  z.1 • embed ground + z.2 • F.vector

def amplitudes : Set (ℂ × ℂ) := {z | ‖z.1‖^2 + ‖z.2‖^2 = 1}

def family : Set Fock.Space := state F '' amplitudes

theorem family_compact : IsCompact (family F) := by
  have hc : IsCompact amplitudes := by
    apply ((isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    · exact isClosed_eq (by fun_prop) continuous_const
    intro z hz
    change ‖z.1‖^2 + ‖z.2‖^2 = 1 at hz
    simp only [Set.mem_prod,Metric.mem_closedBall,dist_zero_right]
    constructor <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]
  exact hc.image (show Continuous (state F) by unfold state; fun_prop)

theorem state_sq (z : ℂ × ℂ) :
    ‖state F z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  have hz : ⟪z.1 • embed ground,z.2 • F.vector⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,← inner_conj_symm,
      show ⟪F.vector,embed ground⟫_ℂ = 0 from Fock.one_ground F.allowed,map_zero,mul_zero,mul_zero]
  rw [state,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz,
    norm_smul,norm_smul,Fock.ground_norm,F.unit,mul_one,mul_one]
  ring

theorem family_unit {x : Fock.Space} (hx : x ∈ family F) : ‖x‖ = 1 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hs : ‖state F z‖^2 = 1 := (state_sq F z).trans hz
  nlinarith [norm_nonneg (state F z)]

theorem qubit_mem (h : transition F B ≠ 0) (r : ℝ) :
    qubit F B r ∈ family F := by
  let k := (Real.sqrt 2 : ℂ)⁻¹
  have heq : state F (k,k * spin F B r) = qubit F B r := by
    rw [qubit,balanced,smul_add,smul_smul]
    rfl
  refine ⟨(k,k * spin F B r),?_,heq⟩
  change ‖k‖^2 + ‖k * spin F B r‖^2 = 1
  have hm := state_sq F (k,k * spin F B r)
  rw [heq,qubit_unit F h r,one_pow] at hm
  exact hm.symm

theorem state_mean (hs : IsSelfAdjoint B) (z : ℂ × ℂ) :
    mean (state F z) B =
      ‖z.1‖^2 * mean (embed ground) B + ‖z.2‖^2 * mean F.vector B +
        2 * (conj z.2 * z.1 * transition F B).re := by
  have h₁ : ⟪embed ground,B F.vector⟫_ℂ = conj (transition F B) := by
    rw [transition,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,hs]
  have hsq (q : ℂ) : ((‖q‖^2 : ℝ) : ℂ) = q * conj q := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have he : ⟪state F z,B (state F z)⟫_ℂ =
      ((‖z.1‖^2:ℝ):ℂ) * ⟪embed ground,B (embed ground)⟫_ℂ +
      ((‖z.2‖^2:ℝ):ℂ) * ⟪F.vector,B F.vector⟫_ℂ +
      (conj z.2 * z.1 * transition F B + conj (conj z.2 * z.1 * transition F B)) := by
    simp only [state,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,h₁,hsq,map_mul,starRingEnd_self_apply]
    unfold transition
    ring
  rw [mean_eq,he,mean_eq,mean_eq]
  simp only [Complex.add_re,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem state_signal (hs : IsSelfAdjoint B) (z : ℂ × ℂ) (s c t : ℝ) :
    responseAt s c (state F z) B t =
      ‖z.1‖^2 * mean (embed ground) B + ‖z.2‖^2 * mean F.vector B +
        2 * (conj z.2 * z.1 * phase (ν * epoch s c t) * transition F B).re := by
  have he (η : ℝ) : Fock.flow η (state F z) = state F (z.1,z.2 * phase (-(ν * η))) := by
    rw [state,map_add,map_smul,map_smul,(Fock.ground_fixed η 0).1,line_flow,smul_smul]
    rfl
  rw [responseAt,he,state_mean F hs]
  dsimp only
  rw [norm_mul,phase_norm,mul_one,map_mul,← phase_neg,neg_neg]
  congr 3
  ring

#print axioms family_compact
#print axioms state_sq
#print axioms family_unit
#print axioms qubit_mem
#print axioms state_mean
#print axioms state_signal

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
