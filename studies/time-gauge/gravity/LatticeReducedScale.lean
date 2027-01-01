import LatticeReducedPencil
import EinsteinKineticScale

/-! # Length scaling of the exact vacuum equations
Rescale q by a² and keep the shifted tensor P unchanged. The scaled
constraint with c is a times the original constraint with ac. -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open HJ (rescale)
open EinsteinKinetic (size size_mul scaled_q scaled_b scaled_v scaled_ric size_cancel
  T_scale T_scaleR)

theorem scaled_w (s : ℝ) (z : Q) :
    (g (rescale (2*s) z)).w = size (-(3*s)) * (g z).w := by
  have h := (g (rescale (2*s) z)).volume
  rw [scaled_v] at h
  calc
    _ = (size (-(3*s)) * (g z).w) *
          (size (3*s) * (g z).v * (g (rescale (2*s) z)).w) := by
        rw [show size (-(3*s)) * (g z).w *
          (size (3*s) * (g z).v * (g (rescale (2*s) z)).w) =
          size (-(3*s))*size (3*s) * ((g z).v * (g z).w) * (g (rescale (2*s) z)).w by ring,
          size_cancel,(g z).volume,one_mul,one_mul]
    _ = _ := by rw [h,mul_one]

theorem scale_kin (u : R) (q P : Tensor R) :
    kin (u • q) P P = u^2 * kin q P P := by
  simp only [kin, both_act, transpose_scale, scale_act, act_scale, pair_mul, scale_pair]
  ring

theorem scaled_energy (s c : ℝ) (z : Q) (P : Tensor R) (hs : Sym P) :
    (g (rescale (2*s) z)).energy (initial (rescale (2*s) z) c P hs) (minimal (3*c^2/16)) =
    Real.exp s • (g z).energy (initial z (Real.exp s*c) P hs)
      (minimal (3*(Real.exp s*c)^2/16)) := by
  rw [initial_energy,initial_energy,sq (pair _ _), sq (pair _ _)]
  change (g (rescale (2*s) z)).w * kin (g (rescale (2*s) z)).q P P -
    (c/2:ℝ) • pair (g (rescale (2*s) z)).q P -
    (g (rescale (2*s) z)).v * (g (rescale (2*s) z)).ric =
      Real.exp s • ((g z).w * kin (g z).q P P - (Real.exp s*c/2:ℝ) • pair (g z).q P -
        (g z).v * (g z).ric)
  have e : size (-(3*s)) * size (2*s)^2 = size s := by
    rw [sq,size_mul,size_mul]; congr 1; ring
  have f : size (3*s) * size (-(2*s)) = size s := by
    rw [size_mul]; congr 1; ring
  have h : size (2*s) = size s * size s := by rw [size_mul,two_mul]
  have a : Real.exp s*c/2 = Real.exp s * (c/2) := by ring
  rw [scaled_w,scaled_v,scaled_ric,scaled_q,scale_kin,scale_pair,a,mul_smul,T_scaleR,
    T_scaleR (Real.exp s),T_scaleR (c/2),T_scaleR (Real.exp s)]
  change _ = size s * ((g z).w * kin (g z).q P P - size s *
    (EinsteinKinetic.T (c/2) * pair (g z).q P) - (g z).v * (g z).ric)
  have u (x y : R) : size (-(3*s)) * x * (size (2*s)^2 * y) = size s * (x*y) := by
    rw [← e]; ring
  have v (x y : R) : size (3*s) * x * (size (-(2*s)) * y) = size s * (x*y) := by
    rw [← f]; ring
  rw [u,v,h]
  ring

theorem scale_volume_gradient (s : ℝ) (z : Q) :
    (volumeCovector (rescale (2*s) z) 1).1 =
      Real.exp s • (volumeCovector z 1).1 := by
  have e : size (3*s) * size (-(2*s)) = size s := by rw [size_mul]; congr 1; ring
  rw [T_scale]
  simp only [volumeCovector,scaled_b,scaled_v,one_mul,← mul_smul]
  change _ = (size s * (half R * (g z).v)) • (g z).b
  congr 1
  rw [← e]
  ring

theorem scaled_vacuum {z : Q} {P : Tensor R} {c s : ℝ} (hp : Sym P)
    (hz : phi z = 0)
    (he : (g z).energy (initial z (Real.exp s*c) P hp) (minimal (3*(Real.exp s*c)^2/16)) = 0)
    (hd : flux (g z).q P = 0) :
    Vacuum c (rescale (2*s) z) (initial (rescale (2*s) z) c P hp) := by
  have E := scaled_energy s c z P hp
  rw [he,smul_zero] at E
  have d : flux (g (rescale (2*s) z)).q P = 0 := by
    funext i
    change flux (Real.exp (2*s) • (g z).q) P i = _
    rw [flux_scale_left,hd,Pi.zero_apply,smul_zero]
  have D (X : Vec R) :
      (g (rescale (2*s) z)).D (initial (rescale (2*s) z) c P hp) integral X = 0 := by
    rw [initial_shift,d]
    simp [dot]
  refine ⟨hz.symm,rfl,rfl,rfl,rfl,E,strong_momentum _ _ rfl D,?_,D⟩
  intro N
  rw [Metric.H,E,mul_zero,map_zero]

#print axioms scaled_energy
#print axioms scaled_vacuum
end ADM.Quantum.LatticeReduced
