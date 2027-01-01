import ScaleTTWaveTrace
import LatticeReducedExponential

/-! # The affine ADM cubic evaluated on the full cosine sum

The exponential-coordinate Einstein vertex contains the mixed term of
the metric Hessian. The affine chart requires subtracting that term. -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler LatticeLift
open EinsteinVertex (k₁ k₂ k₃ A₁ A₂ A₃ wave₁ wave₂ wave₃ tt₁ tt₂ tt₃ freq₁ freq₂ freq₃
  secondMetric)
open LatticeTT (TT tensor freq freq_sq potential_hessian tensor_sym)
open LatticeReduced (stiffness kineticCubic curvatureCubic metricMixed)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {n : ℕ}

theorem kinetic_waveSum (hn : 0 < n) (x y z a b c : ℝ) :
    kineticCubic (waveSum n x y z) (waveSum n a b c) =
      -(x*b*c + y*a*c + z*a*b) := by
  rw [kineticCubic,pair_add,map_add]
  change waveTrace _ _ _ + waveTrace _ _ _ = _
  rw [waveTrace_sum hn,waveTrace_sum hn]
  ring

theorem kinetic_wave (hn : 0 < n) (x y z : ℝ) :
    kineticCubic (waveSum n x y z)
        (waveSum n (x * (3 * (n:ℝ) / 2)) (y * (4 * (n:ℝ) / 2)) (z * (5 * (n:ℝ) / 2))) =
      x*y*z * (-47/4 * (n:ℝ)^2) := by
  rw [kinetic_waveSum hn]
  ring

theorem waveSum_sym (n : ℕ) (x y z : ℝ) : Sym (waveSum n x y z) :=
  sym_plus (sym_plus (sym_scale (tensor_sym _ (tt₁ n).1 _) _)
    (sym_scale (tensor_sym _ (tt₂ n).1 _) _)) (sym_scale (tensor_sym _ (tt₃ n).1 _) _)

private theorem stiffness_wave {p : LatticeTT.Lattice} {A : Tensor ℝ} (ha : TT p A) (a : ℝ) :
    stiffness (packT (tensor p A a)) = (freq p ^ 2 / 2) • packT (tensor p A a) := by
  rw [stiffness,HJ.background,HJ.curvature,HJ.hessianAt_label,freq_sq,packT_tensor]
  exact potential_hessian _ ha _

theorem stiffness_waveSum (n : ℕ) (x y z : ℝ) :
    stiffness (packT (waveSum n x y z)) =
      packT (waveSum n (x * ((3 * (n:ℝ))^2 / 2)) (y * ((4 * (n:ℝ))^2 / 2))
        (z * ((5 * (n:ℝ))^2 / 2))) := by
  simp only [waveSum,wave₁,wave₂,wave₃,map_add,map_smul,stiffness_wave (tt₁ n),
    stiffness_wave (tt₂ n),stiffness_wave (tt₃ n),freq₁,freq₂,freq₃,smul_smul]

theorem metricMixed_waveSum (hn : 0 < n) (x y z : ℝ) :
    metricMixed (waveSum n x y z) (secondMetric (waveSum n x y z)) =
      x*y*z * (50/8 * (n:ℝ)^2) := by
  have hs := waveSum_sym n x y z
  rw [LatticeReduced.metricMixed_eq hs (LatticeReduced.secondSym hs),stiffness_waveSum,
    field_pair,secondMetric,pair_rate,map_smul,smul_eq_mul]
  change -((1/2 : ℝ) * waveTrace _ _ _) = _
  rw [waveTrace_sum hn]
  ring

theorem curvature_waveSum (hn : 0 < n) (x y z : ℝ) :
    curvatureCubic (waveSum n x y z) = x*y*z * (18/25 * (n:ℝ)^2) := by
  have h := LatticeReduced.curvature_change (waveSum n x y z)
  rw [metricMixed_waveSum hn,einstein_waveSum hn] at h
  linear_combination h

theorem cubic_waveSum (hn : 0 < n) (x y z : ℝ) :
    kineticCubic (waveSum n x y z)
      (waveSum n (x * (3 * (n:ℝ) / 2)) (y * (4 * (n:ℝ) / 2)) (z * (5 * (n:ℝ) / 2))) +
    curvatureCubic (waveSum n x y z) = x*y*z * (-1103/100 * (n:ℝ)^2) := by
  rw [kinetic_wave hn,curvature_waveSum hn]
  ring

#print axioms kinetic_waveSum
#print axioms kinetic_wave
#print axioms stiffness_waveSum
#print axioms metricMixed_waveSum
#print axioms curvature_waveSum
#print axioms cubic_waveSum

end ADM.Quantum.ScaleTT
