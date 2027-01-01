import TorusOsgoodOrtho

/-! # Completeness and Parseval for the Gaussian polynomial levels -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

variable {w : Gaussian κ}

theorem raw_zero (h : ∀ r, ⟪gaussKet r,w⟫_ℂ = 0) (μ ν : Multiset κ) :
    (∫ z, conj (wick μ ν z) * w z ∂law κ) = 0 := by
  have e := h (μ,ν)
  rw [amplitude_inner _ _ (g:=fun z => w z) (ae_of_all _ fun _ => rfl),amplitude] at e
  simp only [hermite,map_mul,mul_assoc,integral_const_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by simp [normFactor_ne])

theorem triangular (h : ∀ r, ⟪gaussKet r,w⟫_ℂ = 0) (τ μ ν : Multiset κ) :
    (∫ z, conj (mono τ z * wick μ ν z) * w z ∂law κ) = 0 := by
  induction τ using Multiset.induction_on generalizing μ ν with
  | empty => simpa only [Bargmann.mono_zero,one_mul] using raw_zero h μ ν
  | cons i τ ih =>
    have e (z : κ → ℂ) : z i * wick μ ν z =
        wick (i ::ₘ μ) ν z + (ν.count i:ℂ) * wick μ (ν.erase i) z := by
      rw [wick_cons,create,bar_wick,sub_add_cancel]
    have hint (α β : Multiset κ) : Integrable (fun z =>
        conj (mono τ z * wick α β z) * w z) (law κ) :=
      ((WPoly.mono τ).mul (wick_pol α β)).star.mem.integrable_mul (Lp.memLp w)
    calc
      _ = ∫ z, conj (mono τ z * wick (i ::ₘ μ) ν z) * w z +
          conj (ν.count i:ℂ) * (conj (mono τ z * wick μ (ν.erase i) z) * w z) ∂law κ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [Bargmann.mono_cons,mul_comm (z i),mul_assoc,e]
        simp only [mul_add,map_add,map_mul]
        ring
      _ = 0 := by
        rw [integral_add (hint _ _) ((hint _ _).const_mul _),integral_const_mul,ih,ih,mul_zero,
          add_zero]

theorem gauss_total (h : ∀ r, ⟪gaussKet r,w⟫_ℂ = 0) : w = 0 := by
  apply density_modes w
  intro μ ν
  simpa only [wick_zero,map_mul,starRingEnd_self_apply,mul_comm (mono μ _)] using
    triangular h ν 0 μ

theorem gauss_span :
    (Submodule.span ℂ (Set.range (gaussKet (κ:=κ)))).topologicalClosure = ⊤ := by
  let K := Submodule.span ℂ (Set.range (gaussKet (κ:=κ)))
  have he : Kᗮ = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro w hw
    exact gauss_total (fun r => (K.mem_orthogonal w).mp hw _
      (Submodule.subset_span ⟨r,rfl⟩))
  change K.topologicalClosure = ⊤
  rw [← K.orthogonal_orthogonal_eq_closure,he]
  simp

def gaussBasis (κ : Type) [Fintype κ] [DecidableEq κ] :
    HilbertBasis (Row κ) ℂ (Gaussian κ) :=
  HilbertBasis.mk gaussian_orthonormal gauss_span.ge

theorem gaussBasis_apply (r : Row κ) : gaussBasis κ r = gaussKet r := by
  simp [gaussBasis]

theorem gauss_sum (v w : Gaussian κ) :
    HasSum (fun r => ⟪⟪gaussKet r,v⟫_ℂ,⟪gaussKet r,w⟫_ℂ⟫_ℂ) ⟪v,w⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜:=ℂ) ((gaussBasis κ).repr v) ((gaussBasis κ).repr w)
  simpa only [LinearIsometryEquiv.inner_map_map,HilbertBasis.repr_apply_apply,gaussBasis_apply]
    using h

#print axioms gauss_total
#print axioms gaussBasis
#print axioms gauss_sum
end ADM.Quantum.Osgood
