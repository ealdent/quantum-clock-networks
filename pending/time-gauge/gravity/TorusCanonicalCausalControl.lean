import TorusCanonicalCausalPorts
import TorusCanonicalNearby

/-! # Phase-sensitive and ordinary measurements on the two output vectors -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}


variable {U V : End} {ζ ω : ℂ} {x : ↥neutral}

/-- One uniform exchange estimate for the indicated physical input. -/
structure Report (U V : End) (ω : ℂ) (x : ↥neutral) (ε : ℝ) : Prop where
  first : U ∈ unitary End
  second : V ∈ unitary End
  unit : ‖ω‖ = 1
  gap : ‖(U*V) x - ω • (V*U) x‖ < ε

namespace Report

variable (H : Report U V ω x ε)
include H

theorem povm (hz : ‖ζ‖ = 1) : IsPOVM (effect U V ζ) := order_povm H.first H.second hz

theorem norm_gap (ζ : ℂ) :
    |‖(U*V) x - ζ • (V*U) x‖ - ‖ω-ζ‖ * ‖x‖| < ε := by
  have hv := apply_norm ((unitary End).mul_mem H.second H.first) x
  have h := abs_norm_sub_norm_le ((U*V) x - ζ • (V*U) x) ((ω-ζ) • (V*U) x)
  rw [norm_smul,hv,sub_smul,sub_sub_sub_cancel_right] at h
  exact h.trans_lt H.gap

theorem commutator (hx : ‖x‖ = 1) :
    |‖(U*V - V*U) x‖ - ‖ω-1‖| < ε := by
  simpa only [one_smul,hx,mul_one,ContinuousLinearMap.sub_apply] using H.norm_gap 1

/-- All finite measurements made after choosing just one order give nearly
identical laws. The phase becomes detectable only via coherent control. -/
theorem ordinary (hx : ‖x‖ = 1) {n : ℕ} {F : Fin n → End} (hf : IsPOVM F) :
    ∑ i, |ev ((U*V) x) (F i) - ev ((V*U) x) (F i)| < 2*ε := by
  have hu := (apply_norm ((unitary End).mul_mem H.first H.second) x).trans hx
  have hv := (apply_norm ((unitary End).mul_mem H.second H.first) x).trans hx
  have hw : ‖ω • (V*U) x‖ = 1 := by rw [norm_smul,H.unit,hv,one_mul]
  have same (P : End) : ev (ω • (V*U) x) P = ev ((V*U) x) P := by
    rw [ev_eq,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
      H.unit,Complex.ofReal_one,one_pow,one_mul,ev_eq]
  have h := Cascade.povm_distance hf hu hw
  simp_rw [same] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left H.gap (by norm_num))

/-- Port 1 records the squared distance of the exchange phase from any
chosen unit reference. The error is uniform in that reference. -/
theorem interference (hx : ‖x‖ = 1) (hz : ‖ζ‖ = 1) :
    |ev x (effect U V ζ 1) - ‖ω-ζ‖^2/4| < ε := by
  have hu := (apply_norm ((unitary End).mul_mem H.first H.second) x).trans hx
  have hv := (apply_norm ((unitary End).mul_mem H.second H.first) x).trans hx
  have h₁ := H.norm_gap ζ
  rw [hx,mul_one] at h₁
  have h₂ : ‖(U*V) x - ζ • (V*U) x‖ + ‖ω-ζ‖ ≤ 4 := by
    refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
    rw [hu,norm_smul,hv,hz,H.unit]
    norm_num
  rw [dark_port,← sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    div_lt_iff₀ (by norm_num : (0:ℝ) < 4)]
  rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm ε]
  exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left h₁ (by norm_num))

theorem loop :
    ‖(star (V*U) * (U*V)) x - ω • x‖ < ε := by
  have hv := (unitary End).mul_mem H.second H.first
  have hs : star (V*U) ∈ unitary End := by
    rw [unitary.mem_iff]
    erw [star_star (V*U)]
    exact And.symm (unitary.mem_iff.mp hv)
  have he := H.gap
  rw [← apply_norm hs,map_sub,map_smul,← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp hv).1,ContinuousLinearMap.one_apply] at he
  exact he

end Report

#print axioms Report.povm
#print axioms Report.norm_gap
#print axioms Report.commutator
#print axioms Report.ordinary
#print axioms Report.interference
#print axioms Report.loop

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
