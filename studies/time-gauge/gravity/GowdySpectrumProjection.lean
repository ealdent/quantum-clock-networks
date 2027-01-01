import GowdySpectrumResolvent

/-!
# A countably additive spectral family

Every set of eigenvalue labels gives an orthogonal projection on the
whole space. Disjoint unions converge strongly, without a restriction
on degeneracy. The proof reindexes the unconditional Hilbert expansion.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*}

open scoped Function

namespace Coordinates
variable (b : HilbertBasis ι ℂ E)

def band (S : Set ι) : E →L[ℂ] E :=
  (bounded b (S.indicator (fun _ => 1)) zero_le_one
    (fun i => by by_cases hi : i ∈ S <;> simp [hi])).choose

theorem band_coeff (S : Set ι) (x : E) (i : ι) :
    ⟪b i,band b S x⟫_ℂ = S.indicator (fun j => ⟪b j,x⟫_ℂ) i := by
  classical
  have h := (bounded b (S.indicator (fun _ => 1)) zero_le_one
    (fun i => by by_cases hi : i ∈ S <;> simp [hi])).choose_spec.1 x i
  rw [band,h]
  by_cases hi : i ∈ S <;> simp [hi]

theorem band_sum (S : Set ι) (x : E) :
    HasSum (fun i : S => ⟪b i.val,x⟫_ℂ • b i.val) (band b S x) := by
  change HasSum ((fun i => ⟪b i,x⟫_ℂ • b i) ∘ (↑) : S → E) _
  rw [hasSum_subtype_iff_indicator]
  refine (hasSum b (band b S x)).congr_fun ?_
  intro i
  rw [band_coeff]
  by_cases h : i ∈ S <;> simp [h]

theorem band_self (S : Set ι) (x y : E) :
    ⟪band b S x,y⟫_ℂ = ⟪x,band b S y⟫_ℂ := by
  rw [←b.tsum_inner_mul_inner,←b.tsum_inner_mul_inner x]
  refine tsum_congr fun i => ?_
  rw [←inner_conj_symm (band b S x) (b i),band_coeff,band_coeff,←inner_conj_symm x (b i)]
  by_cases hi : i ∈ S <;> simp [hi]

theorem band_inter (S T : Set ι) (x : E) :
    band b S (band b T x) = band b (S ∩ T) x := by
  refine ext b fun i => ?_
  rw [band_coeff,band_coeff]
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [hi,hj,band_coeff]

theorem band_univ (x : E) : band b Set.univ x = x :=
  ext b fun i => by rw [band_coeff,Set.indicator_of_mem (Set.mem_univ _)]

theorem band_empty (x : E) : band b ∅ x = 0 :=
  ext b fun i => by simp [band_coeff]

theorem band_union {κ : Type*} (S : κ → Set ι) (hd : Pairwise (Disjoint on S)) (x : E) :
    HasSum (fun k => band b (S k) x) (band b (⋃ k, S k) x) := by
  have hu := (Set.unionEqSigmaOfDisjoint hd).symm.hasSum_iff.mpr (band_sum b (⋃ k, S k) x)
  exact hu.sigma (fun k => band_sum b (S k) x)

theorem band_norm (S : Set ι) (x : E) :
    HasSum (S.indicator (fun i => ‖⟪b i,x⟫_ℂ‖^2)) (‖band b S x‖^2) := by
  refine (norm_sq b (band b S x)).congr_fun ?_
  intro i
  rw [band_coeff]
  by_cases h : i ∈ S <;> simp [h]

#print axioms band_sum
#print axioms band_self
#print axioms band_inter
#print axioms band_union
#print axioms band_norm
end Coordinates
end ADM.Gowdy.Operator.Spectrum
