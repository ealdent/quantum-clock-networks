import TensorFormHelicity
import LatticeTTSymbol
import RadialTTFinite

/-! # Assembling the vacuum Hessian from the measured curvature and the regular boundary -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

open HJ.Flow HJ.RadialTT HJ.Riccati
variable {c a k : ℝ} {p : Lattice} {A : Tensor ℝ}

def phaseTerm (c s : ℝ) (v w : Fields J) : ℂ :=
  Complex.I * (((4/c) * pairing (HJ.hessianAt (HJ.rescale s HJ.background) (HJ.curvature 1)
    (HJ.stretch s v)) (HJ.stretch s w):ℝ):ℂ)

def remainder (c : ℝ) (z : ℂ) (v w : Fields J) : ℂ :=
  -response z v w / (2 * (hubble c:ℂ)^2)

def total (c s : ℝ) (v w : Fields J) :=
  phaseTerm c s v w + remainder c (point c (Real.exp (s/2))) v w

theorem imag_point (c a : ℝ) : (point c a).re = 0 := by
  rw [point,← Complex.ofReal_mul,Complex.div_ofReal_re,Complex.I_re,zero_div]

theorem local_eq (hc : c ≠ 0) (ha : 0 < a) (k : ℝ) :
    Complex.I * ((4/c * (a*(k^2/2)) : ℝ):ℂ) =
      ((k:ℂ)^2/point c a)/(2 * (hubble c:ℂ)^2) := by
  have h := Complex.ofReal_ne_zero.mpr hc
  have u := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [point,hubble]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem summed (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) :
    Complex.I * ((4/c * (a*(k^2/2)) : ℝ):ℂ) -
      symbol (point c a) k / (2 * (hubble c:ℂ)^2) =
      Complex.I * modeWidth c a k (datum c) := by
  have hz : 0 ≤ (point c a).re := (imag_point _ _).ge
  rw [local_eq hc ha,← selected hc ha k,transfer,← sub_div]
  congr 1
  linear_combination -(subtract_local hz (point_ne hc ha) hk.le)

theorem lorentzian (hc : c ≠ 0) (hp : p ≠ 0) (h : TT p A)
    (s r : ℝ) (w : Fields J) :
    total c s (mode p A r) w =
      Complex.I * modeWidth c (Real.exp (s/2)) (freq p) (datum c) *
        (pairing (mode p A r) w:ℂ) := by
  have hz : 0 ≤ (point c (Real.exp (s/2))).re := (imag_point _ _).ge
  rw [total,phaseTerm,hessian_mixed s h,← freq_sq,remainder,standing hz hp h,
    ← summed hc (Real.exp_pos _) (freq_pos hp)]
  push_cast
  ring

#print axioms local_eq
#print axioms summed
#print axioms lorentzian

end ADM.Quantum.TensorForm
