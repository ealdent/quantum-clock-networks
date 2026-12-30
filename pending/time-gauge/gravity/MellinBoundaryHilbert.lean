import MellinBoundarySamples
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Hilbert realization of the scalar boundary data

A polynomial is reconstructed from the actual scalar function. Its
inner product is the already constructed Gaussian form on polynomials. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

open Filter
open scoped Topology

def recovered (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) : P :=
  ⟨boundary m c b d z,by
    rw [boundary_eq hm hc hz]
    exact (Moving.pair m c reference b d z).property⟩

theorem recovered_apply (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) (h : R) :
    (recovered hm hc hz b d).val h =
      b + d * value m (rateH c) (fixed z (amp m • (nu z * h))) / (normalization m z : ℂ) := rfl

theorem recovered_eq (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    recovered hm hc hz b d = Moving.pair m c reference b d z :=
  Subtype.ext (boundary_eq hm hc hz b d)

theorem recovered_inner (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d b' d' : ℂ) :
    ⟪embed (recovered hm hc hz b d),embed (recovered hm hc hz b' d')⟫_ℂ =
      conj b * b' + conj d * d' := by
  rw [recovered_eq,recovered_eq]
  exact Moving.pair_inner m c (U := reference) (ShapeTime.reference_pos hz) b d b' d'

theorem boundary_gaussian (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d b' d' : ℂ) :
    HalfFock.expect (HalfFock.adj (recovered hm hc hz b d) * recovered hm hc hz b' d') =
      conj b * b' + conj d * d' := by
  rw [← HalfFock.form_apply,← HalfFock.embed_inner,recovered_inner]

theorem recovered_norm (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    ‖embed (recovered hm hc hz b d)‖ ^ 2 = ‖b‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [recovered_eq]
  exact Moving.pair_norm m c (U := reference) (ShapeTime.reference_pos hz) b d

/-- A linear isometry from the two amplitudes into the actual scalar Hilbert space. -/
def boundaryIsometry (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] HalfFock.Space where
  toFun a := embed (recovered hm hc hz (a 0) (a 1))
  map_add' a b := by
    simp only [recovered_eq,Moving.pair,PiLp.add_apply,add_smul,map_add]
    abel
  map_smul' s a := by
    simp only [recovered_eq,Moving.pair,PiLp.smul_apply,smul_eq_mul,map_add,map_smul,
      RingHom.id_apply,smul_add,smul_smul]
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖embed (recovered hm hc hz (a 0) (a 1))‖ ^ 2 = _
    rw [recovered_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

theorem boundaryIsometry_apply (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z)
    (a : EuclideanSpace ℂ (Fin 2)) :
    boundaryIsometry hm hc hz a = embed (recovered hm hc hz (a 0) (a 1)) := rfl

/-- Strong convergence follows from pointwise limits *within this sector*.
No such implication is used for approximants outside this subspace. -/
theorem boundary_strong_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z)
    {B D : ι → ℂ} {g : R → ℂ}
    (hf : ∀ h, Tendsto (fun i => boundary m c (B i) (D i) z h) l (𝓝 (g h))) :
    ∃ b d : ℂ, g = boundary m c b d z ∧
      Tendsto (fun i => embed (recovered hm hc hz (B i) (D i))) l
        (𝓝 (embed (recovered hm hc hz b d))) := by
  obtain ⟨b,d,hb,hd,he⟩ := boundary_limit hm hc hz hf
  refine ⟨b,d,he,?_⟩
  simp only [recovered_eq,Moving.pair,map_add,map_smul]
  exact (hb.smul tendsto_const_nhds).add (hd.smul tendsto_const_nhds)

#print axioms recovered_eq
#print axioms recovered_inner
#print axioms boundary_gaussian
#print axioms recovered_norm
#print axioms boundaryIsometry
#print axioms boundary_strong_limit
end ADM.Quantum.Response.Mellin
