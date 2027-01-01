import DeSitterWickAction

/-! # A weighted path expansion allowing repeated destinations -/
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


variable {ι : Type} (e : Catalog) (c t : ℝ)

def Absolute (u : ι → Balanced e) (a : ι → ℂ) :=
  ∀ n : ℕ, Summable (fun i => ‖a i‖ * weight e (u i) n)

def presented (u : ι → Balanced e) (a : ι → ℂ) (x : fixed e) : Prop :=
  HasSum (fun i => a i • prepared e c t (u i)) x

theorem Absolute.norm {u : ι → Balanced e} {a : ι → ℂ} (h : Absolute e u a) :
    Summable (fun i => ‖a i‖) := by simpa only [weight,pow_zero,mul_one] using h 0

theorem Absolute.present {u : ι → Balanced e} {a : ι → ℂ} (h : Absolute e u a) :
    Summable (fun i => a i • prepared e c t (u i)) := by
  apply Summable.of_norm
  simpa only [norm_smul,(prepared_orthonormal e c t).norm_eq_one,mul_one] using h.norm e

theorem Absolute.le {u : ι → Balanced e} {a a' : ι → ℂ} (h : Absolute e u a)
    (h' : ∀ i, ‖a' i‖ ≤ ‖a i‖) : Absolute e u a' := by
  intro n
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _))
    (fun i => mul_le_mul_of_nonneg_right (h' i) (weight_nonneg _ _ _)) (h n)

variable (B : Coeffs e) (u : ι → Balanced e) (a : ι → ℂ)

def ends (p : ι × Channel e) := dest e (u p.1) p.2
def nextAmp (p : ι × Channel e) := a p.1 * ampEntry e B (u p.1) p.2

theorem absolute_step (h : Rapid e B) (ha : Absolute e u a) :
    Absolute e (ends e u) (nextAmp e B u a) := by
  intro n
  obtain ⟨C,hC,hb⟩ := majorant h n
  have hm := ((ha (growth n + 3 + n)).mul_left C).mul_of_nonneg (tailWeight_sum e)
    (fun w => mul_nonneg hC (mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _)))
    (tailWeight_nonneg _)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _))
    (fun p => ?_) hm
  simp only [nextAmp,norm_mul,mul_assoc,ends]
  refine le_trans (mul_le_mul_of_nonneg_left (hb (u p.1) p.2) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

theorem basis_paths (h : Rapid e B) (w : Balanced e) :
    presented e c t (dest e w) (ampEntry e B w) (output e c t B h.decay w) := by
  classical
  have h₀ := paths_row e c t B h (prepared e c t w) (prepared_fast e c t w) w
  simp only [pathKet,pathAmp,coord,orthonormal_iff_ite.mp (prepared_orthonormal e c t),
    if_true,one_mul,one_smul] at h₀
  exact h₀

theorem presented_step (h : Rapid e B) (hh : Hermitian e B)
    (ha : Absolute e u a) (x : fast e c t) (hx : presented e c t u a x.val) :
    presented e c t (ends e u) (nextAmp e B u a) (action e c t B h x).val := by
  have hs := (absolute_step e B u a h ha).present e c t
  have hp : HasSum (fun i => a i • output e c t B h.decay (u i))
      (∑' p, nextAmp e B u a p • prepared e c t (ends e u p)) := by
    refine hs.hasSum.prod_fiberwise (fun i => ?_)
    simp only [nextAmp,ends,mul_smul]
    exact HasSum.const_smul (a i) (basis_paths e c t B h (u i))
  have hg : (x.val,∑' p, nextAmp e B u a p • prepared e c t (ends e u p)) ∈
      graph e c t B h.decay := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (HasSum.prodMk hx hp) ?_
    refine Eventually.of_forall (fun s => Submodule.sum_mem _ (fun i _ => ?_))
    exact Submodule.smul_mem _ (a i) (graph_test e c t B h.decay (u i))
  refine hs.hasSum_iff.mpr (sub_eq_zero.mp ?_)
  exact graph_zero e c t B h.decay hh _ (Submodule.sub_mem _ hg
    (series_graph e c t B h x.val x.property)) (sub_self _)

#print axioms absolute_step
#print axioms basis_paths
#print axioms presented_step
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
