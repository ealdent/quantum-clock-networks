import TorusParityProbability

/-! # An exact parity slope for every Planck unit and every norm-continuous Hamiltonian -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

attribute [local instance] TorusUnitary.Path.realE

def path (A : Family) (κ s h : ℝ) (x : ↥neutral) (v : ℝ) := propagator A κ s h v x

def reading (k : Site) (A : Family) (κ s h : ℝ) (x : ↥neutral) (v : ℝ) :=
  chance k (path A κ s h (launch k x) v)

def velocity (k : Site) (B : Operator) (x : ↥neutral) := (⟪parity k x,B x⟫_ℂ).im

variable (k : Site) (A : Family) (κ s : ℝ) {h : ℝ} (x : ↥neutral)

theorem path_derivative (hh : 0 < h) (v : ℝ) :
    HasDerivAt (path A κ s h x)
      ((-Complex.I*(κ:ℂ)) • (A h).H (s+h*v) (path A κ s h x v)) v := by
  have he : HasDerivAt (fun u => s+h*u) h v := by
    simpa using ((hasDerivAt_id' v).const_mul h).const_add s
  have hp := ((A h).U_solves (κ/h) s x (s+h*v) (mem_univ _)).scomp v he
  refine hp.congr_deriv ?_
  rw [Path.generator_apply,← Complex.coe_smul,smul_smul]
  unfold path propagator
  congr 1
  push_cast
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

theorem path_start (h : ℝ) : path A κ s h x 0 = x := by
  rw [path,propagator,mul_zero,add_zero,Path.U_self]
  rfl

theorem path_norm (h v : ℝ) : ‖path A κ s h x v‖ = ‖x‖ := Path.U_norm _ _ _ _ _

theorem real_expectation {B : Operator} (hb : IsSelfAdjoint B) :
    (⟪x,B x⟫_ℂ).im = 0 := by
  have he : conj ⟪x,B x⟫_ℂ = ⟪x,B x⟫_ℂ := (inner_conj_symm _ _).trans (hb.isSymmetric x x)
  have hm := congrArg Complex.im he
  rw [Complex.conj_im] at hm
  linarith

theorem velocity_eq {B : Operator} (hb : IsSelfAdjoint B) :
    2 * (⟪projector k x,(-Complex.I*(κ:ℂ)) • B x⟫_ℂ).re = κ * velocity k B x := by
  rw [inner_smul_right,mul_assoc,neg_mul,Complex.neg_re,Complex.I_mul_re,
    Complex.im_ofReal_mul,project,inner_smul_left,inner_add_left,map_inv₀,map_ofNat,
    show (2:ℂ)⁻¹ = ((2⁻¹:ℝ):ℂ) by norm_num,Complex.im_ofReal_mul,Complex.add_im,
    real_expectation x hb,velocity]
  ring

theorem derivative (hh : 0 < h) (v : ℝ) :
    HasDerivAt (reading k A κ s h x)
      (κ*velocity k ((A h).H (s+h*v)) (path A κ s h (launch k x) v)) v :=
  (chance_deriv k (path_derivative A κ s _ hh v)).congr_deriv
    (velocity_eq k κ _ ((A h).hermitian _))

theorem initial (hh : 0 < h) : deriv (reading k A κ s h x) 0 =
    κ*((offset k ((A h).H s) x).re/2) := by
  rw [(derivative k A κ s x hh 0).deriv,path_start,mul_zero,add_zero,velocity,
    flux _ _ ((A h).hermitian s)]

#print axioms path_derivative
#print axioms velocity_eq
#print axioms derivative
#print axioms initial

end ADM.Quantum.TorusAtlas.Clip.WaveParity
