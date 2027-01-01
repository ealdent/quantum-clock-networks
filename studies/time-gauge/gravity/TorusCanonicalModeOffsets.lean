import TorusCanonicalModeBaseline

/-! # Three nearby positions separate both phase quadratures -/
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

open ADM.Slice.WaveSharp (angle_add)
variable {S : Scan p b} {y : X}

theorem SilentShift.double (hy : SilentShift S y) : SilentShift S (y+y) := by
  simp only [SilentShift,angle_add,hy.1,hy.2,zero_add,and_self]

theorem silent_offsets (S : Scan p b) (q : Profile δ') (hr : 0 < radius) :
    ∃ (y : X) (d : Slot) (F : Line q d 1), ‖y‖ < radius ∧ ‖y+y‖ < radius ∧
      SilentShift S y ∧ F.mode.1 ≠ S.first.mode.1 ∧ F.mode.1 ≠ S.second.mode.1 ∧
      F.reference 0 ≠ F.reference (y+y) := by
  obtain ⟨v,d,F,hv,hs,h₁,h₂,hd⟩ := separate_line S q hr
  let y := (1/2:ℝ) • v
  have hy : y+y = v := by rw [← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  have hb : ‖y‖ < radius := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith
  rw [← hy] at hv hs hd
  rw [SilentShift,angle_add,angle_add] at hs
  exact ⟨y,d,F,hb,hv,⟨by linarith [hs.1],by linarith [hs.2]⟩,h₁,h₂,hd⟩

def twist (y : X) := phase (-angle F.mode.1 y)

theorem reference_shift (y z : X) :
    F.reference (y+z) = twist F y * F.reference z := by
  unfold Line.reference packet twist
  rw [angle_add,mul_zero,zero_sub,neg_add,phase_add,zero_sub,mul_assoc]

theorem reference_twice (y : X) :
    F.reference (y+y) = twist F y ^ 2 * F.reference 0 := by
  have h := reference_shift F y 0
  rw [add_zero] at h
  rw [reference_shift,h,pow_two,mul_assoc]

theorem twist_nonreal (hd : F.reference 0 ≠ F.reference (y+y)) : (twist F y).im ≠ 0 := by
  intro h
  have he : conj (twist F y) = twist F y := by apply Complex.ext <;> simp [h]
  have hu : twist F y ^ 2 = 1 := by
    rw [pow_two]
    have hl := Complex.mul_conj (twist F y)
    rw [he,Complex.normSq_eq_norm_sq,show ‖twist F y‖ = 1 from phase_norm _,one_pow,
      Complex.ofReal_one] at hl
    exact hl
  apply hd
  rw [reference_twice,hu,one_mul]

theorem mark_double (y : X) (l : ℝ) :
    mark F (y+y) l = (1+twist F y) * mark F y l := by
  have h := reference_shift F y 0
  rw [add_zero] at h
  rw [mark,mark,reference_twice,h]
  ring

theorem mark_ne {l : ℝ} (hl : 0 < l) (hd : F.reference 0 ≠ F.reference (y+y)) :
    mark F y l ≠ 0 := by
  have hy : F.reference 0 ≠ F.reference y := by
    intro he
    have h := reference_shift F y 0
    rw [add_zero] at h
    apply hd
    rw [reference_shift,← he,← h,← he]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'))
    (sub_ne_zero.mpr hy)

#print axioms SilentShift.double
#print axioms silent_offsets
#print axioms reference_shift
#print axioms reference_twice
#print axioms twist_nonreal
#print axioms mark_double
#print axioms mark_ne

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
