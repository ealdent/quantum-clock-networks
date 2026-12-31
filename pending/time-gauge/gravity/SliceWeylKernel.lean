import SliceWeylPacket
import SliceWeylCone

/-! # Causal kernels for the electric and magnetic parts of Weyl. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}

/-- Positive-frequency polarization sum after contracting with both test functions. -/
def beam (p : Profile δ) (u v : Slot) (t : ℝ) (x : X) (k : Momentum) : ℂ :=
  (pair p u v k:ℂ) * phase (omega k * t + angle k x)

/-- Pair opposite spatial frequencies before taking the difference. -/
def kernel (p : Profile δ) (u v : Slot) (t : ℝ) (x : X) (k : Momentum) : ℂ :=
  beam p u v t x k - conj (beam p u v t x (-k))

theorem kernel_sym (p : Profile δ) (u v : Slot) (t : ℝ) (x : X) :
    kernel p u v t x = kernel p v u t x := by
  funext k
  simp only [kernel,beam,pair_comm p u v]

theorem kernel_eq (p : Profile δ) (u v : Slot) (t : ℝ) (x : X) (k : Momentum) :
    kernel p u v t x k = ((pair p u v k:ℂ) * phase (omega k*t) -
        (pair p u v (-k):ℂ) * phase (-(omega k*t))) * phase (angle k x) := by
  rw [kernel,beam,beam,energy_neg,angle_neg,map_mul,Complex.conj_ofReal,← phase_neg,
    neg_add,neg_neg,phase_add,phase_add]
  ring

theorem pair_EE_neg (p : Profile δ) (i j m n : I) (k : Momentum) :
    pair p (E i j) (E m n) (-k) = pair p (E i j) (E m n) k := by
  rw [EE_polynomial,EE_polynomial,wave_neg,area_neg,energy_neg,
    ← neg_one_smul ℝ (wave k),quartic_scale]
  norm_num

theorem pair_BE_neg (p : Profile δ) (i j m n : I) (k : Momentum) :
    pair p (B i j) (E m n) (-k) = -pair p (B i j) (E m n) k := by
  rw [pair_BE,pair_BE,wave_neg,area_neg,← neg_one_smul ℝ (wave k),cubic_scale]
  ring

theorem kernel_EE (p : Profile δ) (i j m n : I) (t : ℝ) (x : X) (k : Momentum) :
    kernel p (E i j) (E m n) t x k =
      2 * Complex.I * (((quartic (wave k) i j m n * area p k:ℝ):ℂ) *
        (phase (angle k x) * (sincTime (omega k) t:ℂ))) := by
  by_cases h : k = 0
  · rw [h,kernel_eq,neg_zero,pair_zero,← quartic_eq,← norm_sq,Scalar.omega_zero]
    simp
  have key (s : ℝ) : phase s - phase (-s) = 2 * (Real.sin s:ℂ) * Complex.I := by
    simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  rw [kernel_eq,pair_EE_neg,← mul_sub,key,EE_polynomial,sincTime,
    if_neg (energy_pos h).ne',Complex.ofReal_div,Complex.ofReal_div]
  ring
theorem kernel_BB (p : Profile δ) (i j m n : I) (t : ℝ) (x : X) :
    kernel p (B i j) (B m n) t x = kernel p (E i j) (E m n) t x := by
  funext k
  simp only [kernel,beam,pair_BB]

theorem kernel_BE (p : Profile δ) (i j m n : I) (t : ℝ) (x : X) (k : Momentum) :
    kernel p (B i j) (E m n) t x k =
      2 * (((cubic (wave k) i j m n * area p k:ℝ):ℂ) *
        (phase (angle k x) * (Real.cos (omega k * t):ℂ))) := by
  have key (s : ℝ) : phase s + phase (-s) = 2 * (Real.cos s:ℂ) := by
    simp only [phase,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  rw [kernel_eq,pair_BE_neg,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,← mul_add,key,pair_BE]
  ring

theorem kernel_zero (p : Profile δ) (u v : Slot)
    (h : δ + |t|/2 < chord x y) :
    HasSum (kernel p u v t (x-y)) 0 := by
  have he (i j m n : I) : HasSum (kernel p (E i j) (E m n) t (x-y)) 0 := by
    simpa only [← kernel_EE,mul_zero] using
      (quartic_zero p i j m n h).mul_left (2 * Complex.I)
  have hb (i j m n : I) : HasSum (kernel p (B i j) (E m n) t (x-y)) 0 := by
    simpa only [← kernel_BE,mul_zero] using (cubic_zero p i j m n h).mul_left (2:ℂ)
  cases u <;> cases v
  · exact he _ _ _ _
  · rw [kernel_sym]; exact hb _ _ _ _
  · exact hb _ _ _ _
  · rw [kernel_BB]; exact he _ _ _ _

#print axioms kernel_sym
#print axioms kernel_eq
#print axioms pair_EE_neg
#print axioms pair_BE_neg
#print axioms kernel_EE
#print axioms kernel_BB
#print axioms kernel_BE
#print axioms kernel_zero

end Tidal

end ADM.Slice
