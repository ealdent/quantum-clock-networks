import TorusCanonicalSpectator

/-! # Single-mode quadratures on the common gravitational Fock core -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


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

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open Fock (Core radiation)

def needle (γ : ℂ) (m : Fock.Mode) := if m = F.mode then γ else 0

theorem needle_sum (γ : ℂ) : Summable (fun m => ‖needle F γ m‖^2) := by
  apply summable_of_ne_finset_zero (s:={F.mode})
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [needle,hk]

theorem needle_zero (γ : ℂ) (i : Fin 2) : needle F γ (0,i) = 0 :=
  if_neg (fun e => F.allowed (congrArg Prod.fst e.symm))

def phi (γ : ℂ) := Fock.radiation (needle F γ) (needle_sum F γ) (needle_zero F γ)

def excitation : Fock.Core := Fock.quantum F.mode F.allowed

theorem phi_ground (γ : ℂ) : phi F γ ground = γ • excitation F := by
  let v := embed (phi F γ ground)
  have hv : ‖v‖^2 = ‖γ‖^2 := by
    change ‖Fock.j (Fock.field (needle F γ) (needle_sum F γ) Fock.vacuum)‖ ^2 = _
    rw [Fock.vac_sq,tsum_eq_single F.mode]
    · simp [needle]
    intro j hj
    simp [needle,hj]
  have hc : ⟪F.vector,v⟫_ℂ = γ := by
    rw [Line.vector,Fock.oneGraviton_coeff]
    exact (Fock.vacuum_coeff (needle_sum F γ) F.mode).trans (if_pos rfl)
  have h1 : ‖F.vector‖ = 1 := Fock.oneGraviton_norm _ _
  apply embed.injective
  rw [map_smul]
  change v = γ • F.vector
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he : ‖γ • F.vector - v‖^2 = 0 := by
    rw [norm_sub_sq (𝕜:=ℂ),hv,norm_smul,h1,mul_one,inner_smul_left,hc,
      mul_comm _ γ,Complex.mul_conj]
    change ‖γ‖^2 - 2 * Complex.normSq γ + ‖γ‖^2 = 0
    rw [Complex.normSq_eq_norm_sq]
    ring
  exact (sq_eq_zero_iff.mp he)

theorem needle_overlap (a : Fock.Mode → ℂ) (γ : ℂ) :
    HasSum (fun k => conj (a k) * needle F γ k - conj (needle F γ k) * a k)
      (conj (a F.mode) * γ - conj γ * a F.mode) := by
  apply (hasSum_ite_eq F.mode _).congr_fun
  intro j
  by_cases hj : j = F.mode
  · subst j
    simp [needle]
  simp [needle,hj]

theorem phi_lower :
    phi F 1 (excitation F) + Complex.I • phi F Complex.I (excitation F) =
      (2:ℂ) • ground := by
  have he := Fock.radiation_comm (needle_sum F 1) (needle_sum F Complex.I)
    (needle_zero F 1) (needle_zero F Complex.I) (needle_overlap F (needle F 1) Complex.I)
  have h := DFunLike.congr_fun he ground
  change phi F 1 (phi F Complex.I ground) - phi F Complex.I (phi F 1 ground) =
    (conj (needle F 1 F.mode) * Complex.I - conj Complex.I * needle F 1 F.mode) • ground at h
  rw [phi_ground,phi_ground,map_smul,one_smul,needle,if_pos rfl,map_one,one_mul,
    Complex.conj_I,mul_one,sub_neg_eq_add,← two_mul] at h
  have hr := congrArg (fun v : Fock.Core => (-Complex.I) • v) h
  dsimp only at hr
  rw [smul_sub,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,
    sub_neg_eq_add,smul_smul,mul_left_comm,neg_mul,Complex.I_mul_I,neg_neg,mul_one] at hr
  exact hr

#print axioms needle_sum
#print axioms needle_zero
#print axioms phi_ground
#print axioms needle_overlap
#print axioms phi_lower

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
