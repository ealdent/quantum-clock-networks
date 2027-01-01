import DeSitterWickFast

/-! # Absolute convergence with arbitrary energy moments on the rapid domain -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


variable (e : Catalog) (c t : ℝ) (B : Coeffs e)

abbrev PathIndex := Balanced e × Channel e

def pathAmp (x : fixed e) (p : PathIndex e) : ℂ :=
  coord e c t x p.1 * ampEntry e B p.1 p.2

def pathKet (x : fixed e) (p : PathIndex e) : fixed e :=
  pathAmp e c t B x p • prepared e c t (dest e p.1 p.2)

theorem weighted_paths (h : Rapid e B) (x : fixed e) (hx : x ∈ fast e c t) (n : ℕ) :
    Summable (fun p : PathIndex e =>
      ‖pathAmp e c t B x p‖ * weight e (dest e p.1 p.2) n) := by
  obtain ⟨C,hC,hb⟩ := majorant h n
  have hm := ((hx (growth n + 3 + n)).mul_left C).mul_of_nonneg (tailWeight_sum e)
    (fun w => mul_nonneg hC (mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _)))
    (tailWeight_nonneg _)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _))
    (fun p => ?_) hm
  simp only [pathAmp,norm_mul,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (hb p.1 p.2) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

theorem paths_summable (h : Rapid e B) (x : fixed e) (hx : x ∈ fast e c t) :
    Summable (pathKet e c t B x) := by
  apply Summable.of_norm
  simpa only [pathKet,norm_smul,(prepared_orthonormal e c t).norm_eq_one,weight,pow_zero,mul_one]
    using weighted_paths e c t B h x hx 0

def series (x : fixed e) : fixed e := ∑' p, pathKet e c t B x p

theorem series_fast (h : Rapid e B) (x : fixed e) (hx : x ∈ fast e c t) :
    series e c t B x ∈ fast e c t :=
  fast_of_sum e c t (pathAmp e c t B x) (fun p => dest e p.1 p.2)
    (paths_summable e c t B h x hx).hasSum (weighted_paths e c t B h x hx)

#print axioms weighted_paths
#print axioms paths_summable
#print axioms series_fast
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
