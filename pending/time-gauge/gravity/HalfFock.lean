import HalfFockForm
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Hilbert completion of the faithful half-density cylinder representation

The norm is constructed from Gaussian moments. A separate type avoids
changing the pointwise function topology of the original algebra.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace UniformSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

def Carrier := P
instance carrierGroup : AddCommGroup Carrier := inferInstanceAs (AddCommGroup P)
instance carrierModule : Module ℂ Carrier := inferInstanceAs (Module ℂ P)

def lift : P ≃ₗ[ℂ] Carrier where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def polar : InnerProductSpace.Core ℂ Carrier where
  inner p q := form p q
  conj_inner_symm p q := form_conj p q
  re_inner_nonneg p := form_nonneg p
  add_left p q r := by
    rw [map_add]
    rfl
  smul_left p q c := by
    change form (c • (p:P)) q = _
    rw [map_smulₛₗ]
    rfl
  definite p h := form_definite.mp h

instance normed : NormedAddCommGroup Carrier :=
  letI := polar
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)

instance hilbertCore : InnerProductSpace ℂ Carrier :=
  letI := polar
  letI : NormedSpace ℂ Carrier := InnerProductSpace.Core.toNormedSpace
  { polar with
    norm_sq_eq_re_inner := fun x => by
      change Real.sqrt (form x x).re ^ 2 = (form x x).re
      exact Real.sq_sqrt (form_nonneg x) }

abbrev Space := Completion Carrier

def into : Carrier →ₗᵢ[ℂ] Space := Completion.toComplₗᵢ
def embed : P →ₗ[ℂ] Space := into.toLinearMap.comp lift.toLinearMap

theorem embed_inner (p q : P) : ⟪embed p,embed q⟫_ℂ = form p q := by
  change ⟪(↑(lift p) : Space),(↑(lift q) : Space)⟫_ℂ = _
  rw [Completion.inner_coe]
  rfl

theorem embed_injective : Function.Injective embed :=
  into.injective.comp lift.injective

theorem embed_dense : DenseRange embed := by
  intro x
  have hd : DenseRange into := Completion.denseRange_coe
  refine closure_mono ?_ (hd x)
  rintro _ ⟨y,rfl⟩
  exact ⟨lift.symm y,rfl⟩

theorem embed_one : ‖embed 1‖ = 1 := by
  have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (embed 1)
  rw [embed_inner,form_one] at h
  change ‖embed 1‖^2 = 1 at h
  nlinarith [norm_nonneg (embed 1)]

theorem embed_field (f g : R) : ⟪embed (field f), embed (field g)⟫_ℂ = (avg (f*g):ℂ) := by
  rw [embed_inner,form_apply,adj_field,covariance]

theorem symmetric_field (f : R) (p q : P) :
    ⟪embed (field f * p),embed q⟫_ℂ = ⟪embed p,embed (field f * q)⟫_ℂ := by
  rw [embed_inner,embed_inner,form_field]

theorem symmetric_D (X : Vec R) (p q : P) :
    ⟪embed (D X p),embed q⟫_ℂ = ⟪embed p,embed (D X q)⟫_ℂ := by
  rw [embed_inner,embed_inner,form_D]

#print axioms embed_inner
#print axioms embed_injective
#print axioms embed_dense
#print axioms embed_one
#print axioms embed_field
#print axioms symmetric_field
#print axioms symmetric_D
end ADM.Quantum.HalfFock
