import SplitUnitFrame

/-! # A finite-rank self-adjoint extension on the whole Hilbert space -/
noncomputable section
namespace ADM.SplitWick.FiniteCut
open Grid MvPolynomial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2200
variable {β κ : Type}
open Recovery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {I : Finset ((β × κ) →₀ ℕ)} {A : Op β κ}


open scoped Classical

/-- The span of the selected normalized occupation vectors. -/
def sector (J : Poly β κ → H) (I : Finset ((β × κ) →₀ ℕ)) : Submodule ℂ H :=
  Submodule.span ℂ (↑(I.image fun n => J (basis n)) : Set H)

theorem sector_finite (J : Poly β κ → H) (I : Finset ((β × κ) →₀ ℕ)) :
    FiniteDimensional ℂ (sector J I) := by
  unfold sector
  infer_instance

theorem sector_basis (J : Poly β κ → H) {n : (β × κ) →₀ ℕ} (hn : n ∈ I) :
    J (basis n) ∈ sector J I :=
  Submodule.subset_span (Finset.mem_image_of_mem _ hn)

theorem sector_proj (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ)) (u : Poly β κ) :
    J (proj I u) ∈ sector J I := by
  rw [proj_expansion,embed_sum hJ]
  exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (sector_basis J hn)

/-- The unshifted Hamiltonian as an explicit finite sum of rank-one maps. -/
def bounded (J : Poly β κ → H) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) :
    Slice.Pair.Op H :=
  ∑ n ∈ I, (innerSL ℂ (J (basis n))).smulRight (J (compress I A (basis n)))

theorem bounded_apply (J : Poly β κ → H) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) (x : H) :
    bounded J I A x = ∑ n ∈ I, ⟪J (basis n),x⟫_ℂ • J (compress I A (basis n)) := by
  rw [bounded,ContinuousLinearMap.sum_apply]
  rfl

theorem bounded_test (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) (u : Poly β κ) :
    bounded J I A (J u) = J (compress I A u) := by
  rw [bounded_apply,compress_expansion hJ]

theorem bounded_zero (A : Op β κ) {x : H} (hx : x ∈ (sector J I)ᗮ) :
    bounded J I A x = 0 := by
  rw [bounded_apply]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Submodule.inner_right_of_mem_orthogonal (sector_basis J hn) hx,zero_smul]

theorem bounded_range (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) :
    LinearMap.range (bounded J I A).toLinearMap ≤ sector J I := by
  rintro _ ⟨x,rfl⟩
  change bounded J I A x ∈ sector J I
  rw [bounded_apply]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
  rw [compress_apply]
  exact sector_proj hJ I _

theorem finite_rank (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) :
    FiniteDimensional ℂ (LinearMap.range (bounded J I A).toLinearMap) := by
  letI := sector_finite J I
  exact Submodule.finiteDimensional_of_le (bounded_range hJ I A)

theorem rank_bound (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) :
    Module.finrank ℂ (LinearMap.range (bounded J I A).toLinearMap) ≤ I.card := by
  letI := sector_finite J I
  refine (Submodule.finrank_mono (bounded_range hJ I A)).trans ?_
  exact (finrank_span_finset_le_card (R:=ℂ) (I.image fun n => J (basis n))).trans
    Finset.card_image_le

theorem bounded_self [CompleteSpace H] (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ))
    (ha : ∀ p q, gram (A p) q = gram p (A q)) : IsSelfAdjoint (bounded J I A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  refine hJ.dense.induction_on₂ (p:=fun x y =>
    ⟪bounded J I A x,y⟫_ℂ = ⟪x,bounded J I A y⟫_ℂ) (isClosed_eq ?_ ?_) ?_
  · exact ((bounded J I A).continuous.comp continuous_fst).inner continuous_snd
  · exact continuous_fst.inner ((bounded J I A).continuous.comp continuous_snd)
  intro u v
  rw [bounded_test hJ,bounded_test hJ,hJ.inner,hJ.inner,compress_symm I ha]

#print axioms sector
#print axioms sector_finite
#print axioms sector_basis
#print axioms sector_proj
#print axioms bounded
#print axioms bounded_apply
#print axioms bounded_test
#print axioms bounded_zero
#print axioms bounded_range
#print axioms finite_rank
#print axioms rank_bound
#print axioms bounded_self
end ADM.SplitWick.FiniteCut
