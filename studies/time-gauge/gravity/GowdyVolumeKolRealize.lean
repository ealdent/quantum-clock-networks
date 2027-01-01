import GowdyVolumeKolBase

/-! # Constructing the minimal Hilbert realization

A finitely supported formal sum carries the sesquilinear form of K.
Completing the associated seminorm identifies null vectors, including
all linear relations forced by a degenerate kernel. The formal space
receives this seminorm only inside the construction.
-/
noncomputable section
namespace ADM.Gowdy.VolumeKol
open Filter Set UniformSpace
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {K : ℝ → ℝ → ℂ}

private def form (K : ℝ → ℝ → ℂ) (x y : ℝ →₀ ℂ) : ℂ :=
  x.sum fun p a => y.sum fun q b => conj a * b * K p q

private theorem hermitian (h : Normalized K) (x y : ℝ →₀ ℂ) :
    conj (form K y x) = form K x y := by
  simp only [form,Finsupp.sum,map_sum,map_mul,starRingEnd_self_apply,h.hermitian]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem add_left (x y z : ℝ →₀ ℂ) : form K (x+y) z = form K x z + form K y z := by
  unfold form
  rw [Finsupp.sum_add_index']
  · simp
  · intro p a b
    simp only [map_add,add_mul,Finsupp.sum,Finset.sum_add_distrib]

private theorem smul_left (x y : ℝ →₀ ℂ) (c : ℂ) : form K (c • x) y = conj c * form K x y := by
  unfold form
  rw [Finsupp.sum_smul_index (by simp)]
  simp only [Finsupp.sum,map_mul,mul_assoc,Finset.mul_sum]

private def pre (h : Normalized K) : PreInnerProductSpace.Core ℂ (ℝ →₀ ℂ) where
  inner := form K
  conj_inner_symm := hermitian h
  re_inner_nonneg x := h.positive x.support x
  add_left := add_left
  smul_left := smul_left

private theorem generated {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : (ℝ →₀ ℂ) →ₗ[ℂ] E) (hJ : DenseRange J) :
    Dense (Submodule.span ℂ (range (fun p => J (Finsupp.single p 1))) : Set E) := by
  intro z
  refine closure_mono ?_ (hJ z)
  rintro _ ⟨x,rfl⟩
  have he : (∑ p ∈ x.support, x p • (Finsupp.single p 1 : ℝ →₀ ℂ)) = x := by
    simp only [Finsupp.smul_single_one]
    exact Finsupp.sum_single x
  rw [← he,map_sum]
  exact Submodule.sum_mem _ fun p _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl⟩)

/-- Separated completion of the finite Gram form on momentum labels. -/
def Normalized.realize (h : Normalized K) : Realization K := by
  letI := pre h
  letI : SeminormedAddCommGroup (ℝ →₀ ℂ) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ (ℝ →₀ ℂ) := InnerProductSpace.Core.toNormedSpace
  letI : InnerProductSpace ℂ (ℝ →₀ ℂ) :=
    { pre h with
      norm_sq_eq_re_inner := fun x => by
        change Real.sqrt (form K x x).re ^ 2 = (form K x x).re
        exact Real.sq_sqrt (h.positive x.support x) }
  let H := Completion (ℝ →₀ ℂ)
  let J : (ℝ →₀ ℂ) →ₗᵢ[ℂ] H := Completion.toComplₗᵢ
  let e : ℝ → H := fun p => J (Finsupp.single p 1)
  have he (p q : ℝ) : ⟪e p,e q⟫_ℂ = K p q := by
    unfold e
    rw [J.inner_map_map]
    change form K (Finsupp.single p 1) (Finsupp.single q 1) = K p q
    simp [form]
  exact { E := H
          e := e
          continuous := seed_continuous h.diag h.continuous he
          unit := seed_unit h.diag he
          gram := he
          dense := generated J.toLinearMap Completion.denseRange_coe }

def realize (K : ℝ → ℝ → ℂ) (hd : ∀ p, K p p = 1)
    (hh : ∀ p q, conj (K q p) = K p q)
    (hc : Continuous (Function.uncurry K))
    (hp : ∀ (F : Finset ℝ) (w : ℝ → ℂ),
      0 ≤ (∑ p ∈ F, ∑ q ∈ F, conj (w p) * w q * K p q).re) :
    Realization K := Normalized.realize ⟨hd,hh,hc,hp⟩

theorem realization_iff : Nonempty (Realization K) ↔ Normalized K :=
  ⟨fun ⟨R⟩ => R.normalized,fun h => ⟨h.realize⟩⟩

#print axioms Normalized.realize
#print axioms realize
#print axioms realization_iff

end ADM.Gowdy.VolumeKol
