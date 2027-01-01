import DeSitterWickBound

/-! # A dense energy-weighted ℓ¹ domain in the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


variable (e : Catalog) (c t : ℝ)

def coord (x : fixed e) (w : Balanced e) : ℂ := ⟪prepared e c t w,x⟫_ℂ

def fast : Submodule ℂ (↥(fixed e)) where
  carrier := {x | ∀ n : ℕ, Summable (fun w => ‖coord e c t x w‖ * weight e w n)}
  zero_mem' := by simp [coord]; exact summable_zero
  add_mem' {x y} hx hy n := by
    refine Summable.of_nonneg_of_le (fun w => mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _))
      (fun w => ?_) ((hx n).add (hy n))
    simp only [coord,inner_add_right,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (weight_nonneg _ _ _)
  smul_mem' z x hx n := by
    simpa only [coord,inner_smul_right,norm_mul,mul_assoc] using (hx n).mul_left ‖z‖

theorem fast_iff (x : fixed e) : x ∈ fast e c t ↔
    ∀ n : ℕ, Summable (fun w => ‖⟪prepared e c t w,x⟫_ℂ‖ * (1+energy e w.val)^n) := Iff.rfl

theorem prepared_fast (u : Balanced e) : prepared e c t u ∈ fast e c t := by
  classical
  intro n
  apply (hasSum_single u ?_).summable
  intro v hv
  simp [coord,orthonormal_iff_ite.mp (prepared_orthonormal e c t),hv]

theorem core_fast : core e c t ≤ fast e c t :=
  Submodule.span_le.mpr (by rintro _ ⟨w,rfl⟩; exact prepared_fast e c t w)

theorem fast_dense : Dense (fast e c t : Set (fixed e)) :=
  (dense e c t).mono (core_fast e c t)

theorem expansion (x : fixed e) : HasSum (fun w => coord e c t x w • prepared e c t w) x := by
  simpa only [coord,HilbertBasis.repr_apply_apply,occupation_apply] using
    (occupation e c t).hasSum_repr x

/-- An absolutely decreasing expansion may reach the same output occupation
many times. Combining equal destinations preserves all weighted bounds. -/
theorem fast_of_sum {ι : Type} {x : fixed e} (a : ι → ℂ) (u : ι → Balanced e)
    (hs : HasSum (fun i => a i • prepared e c t (u i)) x)
    (h : ∀ n : ℕ, Summable (fun i => ‖a i‖ * weight e (u i) n)) : x ∈ fast e c t := by
  classical
  intro n
  let F : ι × Balanced e → ℝ := fun p =>
    if p.2 = u p.1 then ‖a p.1‖ * weight e (u p.1) n else 0
  have hf (i : ι) : HasSum (fun v => F (i,v)) (‖a i‖ * weight e (u i) n) :=
    hasSum_ite_eq (u i) (‖a i‖ * weight e (u i) n)
  have hz : 0 ≤ F := by
    intro p
    dsimp [F]
    split
    · exact mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _)
    · exact le_rfl
  have hf' : Summable F := (summable_prod_of_nonneg hz).mpr
    ⟨fun i => (hf i).summable, (h n).congr fun i => (hf i).tsum_eq.symm⟩
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _))
    (fun w => ?_) hf'.prod_symm.prod
  have hp : HasSum (fun i => ⟪prepared e c t w, a i • prepared e c t (u i)⟫_ℂ)
      (coord e c t x w) := hs.mapL (innerSL ℂ (prepared e c t w))
  have ht := hp.mul_right (weight e w n : ℂ)
  have he := ht.norm_le_of_bounded (hf'.prod_symm.prod_factor w).hasSum (by
    intro i
    change ‖⟪prepared e c t w,a i • prepared e c t (u i)⟫_ℂ * (weight e w n : ℂ)‖ ≤ F (i,w)
    simp only [inner_smul_right,orthonormal_iff_ite.mp (prepared_orthonormal e c t),F]
    by_cases hw : w = u i
    · simp [hw,abs_of_nonneg (weight_nonneg _ _ _)]
    · simp [hw])
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _ _ _)] using he

#print axioms core_fast
#print axioms fast_dense
#print axioms fast_of_sum
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
