import LapseShellWard
import ADMVolumeSymbol
import ADMVolumeSpatial
import TorusMotionNorm

/-! # Exact identification with the gravitational symbols at smooth positive metrics -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus

open Wheeler
open Motion (L_sq L_cs L_mean L_nonneg L_mul)
namespace Smooth

def density (v : R) : R →ₗ[ℝ] ℝ where
  toFun p := avg (p*v)
  map_add' p q := by simp only [add_mul,map_add]
  map_smul' r p := by simp only [smul_mul_assoc,map_smul,RingHom.id_apply]

def vol (z : Q) : Volume where
  A := density (g z).v
  bound := Motion.L (g z).v
  pos := by
    change 0 < avg (1 * (g z).v)
    rw [one_mul]
    exact avg_pos _ (g_positive z)
  cs p := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (L_cs p (g z).v) 2
    rw [sq_abs,mul_pow,L_sq p,mul_comm (avg _)] at h
    exact h

def weight (z : Q) : Flux where
  J i j := density ((g z).b i j * (g z).v)
  bound := ∑ i, ∑ j, Motion.L ((g z).b i j * (g z).v)
  le i j p B h := by
    have hb : 0 ≤ B := (abs_nonneg _).trans (h 0)
    let f a b := Motion.L ((g z).b a b * (g z).v)
    have hl : f i j ≤ ∑ a, ∑ b, f a b :=
      le_trans (Finset.single_le_sum (f:=f i) (fun _ _ => L_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f:=fun a => ∑ b, f a b)
          (fun _ _ => Finset.sum_nonneg fun _ _ => L_nonneg _) (Finset.mem_univ i))
    change |avg (p * _)| ≤ _
    refine (L_mean _).trans ((L_mul h _).trans ?_)
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) hb

theorem read (z : Q) (p : R) :
    region.calculus.value z (smearedVolume p) = (vol z).A p := volume_value z p

theorem local_symbol (z : Q) (N p : R) :
    Symbol.A (g z) N (volumeCovector z p) =
    Symbol.A (g z) 1 (volumeCovector z (N*p)) := by
  rw [volume_symbol,volume_symbol,one_mul]

theorem double (z : Q) (N p q : R) :
    -2 * avg (Symbol.contract (volumeCovector z p)
      (Symbol.A (g z) N (volumeCovector z q))) = (3/4 : ℝ) * (vol z).A (N*p*q) := by
  rw [volume_pair,map_smul,smul_eq_mul]
  change _ = (3/4:ℝ) * avg (N*p*q * (g z).v)
  ring

theorem change (z : Q) (N p : R) :
    region.calculus.value z ((deform 1 N).S (smearedVolume p)) = (weight z).change N p := by
  rw [deform_volume,volume_value,Flux.change]
  change -avg _ = -(∑ i, ∑ j, avg (chart.d i p * chart.d j N * ((g z).b i j * (g z).v)))
  simp only [Electric.Chart.dir,Metric.metricShift,applyVec,Metric.wedge,grad,
    Pi.sub_apply,Pi.smul_apply,Derivation.map_one_eq_zero,smul_eq_mul,one_mul,
    mul_zero,sub_zero,Finset.sum_mul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

end Smooth
end Torus
#print axioms Torus.Smooth.local_symbol
#print axioms Torus.Smooth.double
#print axioms Torus.Smooth.change
end ADM.LapseShell
