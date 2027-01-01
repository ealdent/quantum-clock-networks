import TorusSharpGraph
import TorusSharpDomain

/-! # A common occupation truncation of the neutral core -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {h : ℝ} {i k : Fin 5} {x y q p : ↥neutral}

theorem e_orthonormal : Orthonormal ℂ (fun μ : Occ => j (e μ)) :=
  orthonormal_iff_ite.mpr inner_e

theorem e_total : (Submodule.span ℂ (Set.range fun μ : Occ => j (e μ))).topologicalClosure = ⊤ := by
  simp_rw [j_e]
  rw [← Finsupp.range_linearCombination]
  apply eq_top_iff.mpr
  intro v _
  exact j_dense v

def eBasis : HilbertBasis Occ ℂ ↥neutral := HilbertBasis.mk e_orthonormal e_total.ge

theorem eBasis_apply (μ : Occ) : eBasis μ = j (e μ) := by simp [eBasis]

theorem e_expansion (x : ↥neutral) : HasSum (fun μ : Occ => ⟪j (e μ),x⟫_ℂ • j (e μ)) x := by
  simpa only [HilbertBasis.repr_apply_apply,eBasis_apply] using eBasis.hasSum_repr x

/-- Truncate the input itself, in the neutral occupation basis, before
applying the unbounded operators on the core. -/
def finitePart (x : ↥neutral) (s : Finset Occ) : D :=
  ∑ μ ∈ s, ⟪j (e μ),x⟫_ℂ • e μ

theorem finitePart_limit (x : ↥neutral) :
    Tendsto (fun s => j (finitePart x s)) atTop (𝓝 x) := by
  simp only [finitePart,map_sum,map_smul]
  exact e_expansion x

private theorem lower_expansion (i : Fin 5)
    (hw : ∀ μ : Occ, ⟪j (e μ),y⟫_ℂ = ⟪j (raise i (e μ)),x⟫_ℂ) :
    HasSum (fun μ : Occ => ⟪j (e μ),x⟫_ℂ • j (lower i (e μ))) y := by
  refine ((up_injective i).hasSum_iff ?_).mp ?_
  · intro μ hμ
    have hn : mode i ∉ μ.val := fun hm => hμ ⟨_,up_down i μ hm⟩
    rw [lower_absent hn,map_zero,smul_zero]
  · refine (e_expansion y).congr_fun fun μ => ?_
    rw [Function.comp_apply,hw,raise_e,map_smul,inner_smul_left,conj_amp,lower_up,
      map_smul,smul_smul,mul_comm]

private theorem raise_expansion (i : Fin 5)
    (hw : ∀ μ : Occ, ⟪j (e μ),y⟫_ℂ = ⟪j (lower i (e μ)),x⟫_ℂ) :
    HasSum (fun μ : Occ => ⟪j (e μ),x⟫_ℂ • j (raise i (e μ))) y := by
  have hn : ∀ μ : Occ, μ ∉ Set.range (up i) → ⟪j (e μ),y⟫_ℂ • j (e μ) = 0 := by
    intro μ hμ
    have ha : mode i ∉ μ.val := fun hm => hμ ⟨_,up_down i μ hm⟩
    rw [hw,lower_absent ha,map_zero,inner_zero_left,zero_smul]
  have ht := ((up_injective i).hasSum_iff
    (f := fun μ : Occ => ⟪j (e μ),y⟫_ℂ • j (e μ)) hn).mpr (e_expansion y)
  refine ht.congr_fun fun μ => ?_
  rw [Function.comp_apply,hw,lower_up,map_smul,inner_smul_left,conj_amp,raise_e,
    map_smul,smul_smul,mul_comm]

theorem finitePart_lower (i : Fin 5)
    (hw : ∀ μ : Occ, ⟪j (e μ),y⟫_ℂ = ⟪j (raise i (e μ)),x⟫_ℂ) :
    Tendsto (fun s => j (lower i (finitePart x s))) atTop (𝓝 y) := by
  simp only [finitePart,map_sum,map_smul]
  exact lower_expansion i hw

theorem finitePart_raise (i : Fin 5)
    (hw : ∀ μ : Occ, ⟪j (e μ),y⟫_ℂ = ⟪j (lower i (e μ)),x⟫_ℂ) :
    Tendsto (fun s => j (raise i (finitePart x s))) atTop (𝓝 y) := by
  simp only [finitePart,map_sum,map_smul]
  exact raise_expansion i hw

#print axioms e_expansion
#print axioms finitePart_limit
#print axioms finitePart_lower
#print axioms finitePart_raise

end ADM.Quantum.Sharp.Free
