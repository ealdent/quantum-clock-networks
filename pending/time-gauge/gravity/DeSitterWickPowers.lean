import DeSitterWickStable

/-! # Strong convergence of every fixed power of the cutoff operators -/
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


variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Rapid e B)

theorem stable_powers (hh : Hermitian e B) (x : fast e c t) (n : ℕ) :
    Stable e c t (fun s => (finiteAction e c t B s h ^ n) x) ((action e c t B h ^ n) x) := by
  induction n with
  | zero => simpa using stable_const e c t x
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact stable_step e c t B h hh ih

theorem powers_limit (hh : Hermitian e B) (x : fast e c t) (n : ℕ) :
    Tendsto (fun s => ((finiteAction e c t B s h ^ n) x).val) atTop
      (𝓝 ((action e c t B h ^ n) x).val) :=
  stable_limit e c t (stable_powers e c t B h hh x n)

theorem core_powers_limit (hh : Hermitian e B) (x : core e c t) (n : ℕ) :
    Tendsto (fun s => ((finiteOp e c t B s ^ n) x).val) atTop
      (𝓝 ((action e c t B h ^ n) ⟨x.val,core_fast e c t x.property⟩).val) := by
  simpa only [finiteAction_powers e c t B _ h hh x] using
    powers_limit e c t B h hh ⟨x.val,core_fast e c t x.property⟩ n

theorem finite_integral (a b : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (s : Finset Site)
    (x : core e c t) :
    (finiteOp e c t (smear e a b c f) s x).val =
      ∫ r in a..b, f r • interaction e c t r s x :=
  (smear_cutoff e c t a b f hf s x).symm

#print axioms stable_powers
#print axioms powers_limit
#print axioms core_powers_limit
#print axioms finite_integral
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
