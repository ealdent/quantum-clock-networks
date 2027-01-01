import SliceKernel
import TorusUnitaryEvolution

/-! # Pointwise unitary dressing and the common invariant domain -/
noncomputable section
namespace ADM.Slice.Dressed
open Quantum.TorusUnitary (Path)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : Frame} {S : Finset X} {R R₀ d : Surface} {U W : Surface → Surface}
  {A : Path E} {h : ℝ} {T : Surface → ℝ}

/-- Transport all sections, before choosing a common domain. -/
def twist (A : Path E) (h : ℝ) (T : Surface → ℝ) :
    (Surface → E) ≃ₗ[ℂ] (Surface → E) where
  toFun F R := A.U h⁻¹ 0 (T R) (F R)
  invFun F R := A.U h⁻¹ (T R) 0 (F R)
  map_add' F G := funext fun R => map_add (A.U h⁻¹ 0 (T R)) (F R) (G R)
  map_smul' a F := funext fun R => map_smul (A.U h⁻¹ 0 (T R)) a (F R)
  left_inv F := funext fun R => A.U_inverse h⁻¹ 0 (T R) (F R)
  right_inv F := funext fun R => A.U_inverse h⁻¹ (T R) 0 (F R)

/-- Actual functions on surfaces. The original test space need not be
preserved by a propagator with only one derivative. -/
def space (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame) (S : Finset X) :
    Submodule ℂ (Surface → E) :=
  (domain f S E).map (twist A h T).toLinearMap

def dress (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame) (S : Finset X) :
    ↥(domain f S E) ≃ₗ[ℂ] ↥(space A h T f S) :=
  (twist A h T).submoduleMap (domain f S E)

theorem dress_apply (Φ : ↥(domain f S E)) (R : Surface) :
    (dress A h T f S Φ).val R = A.U h⁻¹ 0 (T R) (Φ.val R) := rfl

theorem undress_apply (Ψ : ↥(space A h T f S)) (R : Surface) :
    ((dress A h T f S).symm Ψ).val R = A.U h⁻¹ (T R) 0 (Ψ.val R) := rfl

theorem norm_dress (Φ : ↥(domain f S E)) (R : Surface) :
    ‖(dress A h T f S Φ).val R‖ = ‖Φ.val R‖ := A.U_norm _ _ _ _

/-- Every deformation acts on the very same transported linear space. -/
def gen (A : Path E) (h : ℝ) (T : Surface → ℝ) (hu : Direction f S U) :
    Module.End ℂ ↥(space A h T f S) :=
  (dress A h T f S).conj (generator E h hu)

theorem gen_dress (hu : Direction f S U) (Φ : ↥(domain f S E)) :
    gen A h T hu (dress A h T f S Φ) = dress A h T f S (generator E h hu Φ) := by
  rw [gen, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

theorem gen_apply (hu : Direction f S U) (Ψ : ↥(space A h T f S)) (R : Surface) :
    (gen A h T hu Ψ).val R =
      A.U h⁻¹ 0 (T R) ((generator E h hu ((dress A h T f S).symm Ψ)).val R) := rfl

theorem gen_off (hu : Direction f S U) (Ψ : ↥(space A h T f S)) (hg : ¬Good f S R) :
    (gen A h T hu Ψ).val R = 0 := by
  change A.U h⁻¹ 0 (T R)
    ((-Complex.I * (h:ℂ)) • delta f S U ((dress A h T f S).symm Ψ).val R) = 0
  rw [delta_off hg, smul_zero, map_zero]

private theorem conj_br {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N) (u v : Module.End ℂ M) :
    e.conj (u * v - v * u) = e.conj u * e.conj v - e.conj v * e.conj u := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearEquiv.conj_apply_apply, map_sub,
    LinearEquiv.symm_apply_apply]

/-- Off-shell closure with the same surface-dependent inverse metric. -/
theorem hypersurface (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame)
    {N M : X → ℝ} {B C : X → X}
    (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    let L := gen A h T (Direction.deform f hn hb)
    let R := gen A h T (Direction.deform f hm hc)
    L * R - R * L =
      (Complex.I * (h:ℂ)) • gen A h T (Direction.compose f hn hb hm hc) := by
  have hx := congrArg (dress A h T f S).conj (Slice.hypersurface f E h hn hb hm hc)
  rw [conj_br, map_smul] at hx
  exact hx

/-- Joint kernel for all lapse and shift germs on this domain. -/
def Solves (Ψ : ↥(space A h T f S)) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B),
    gen A h T (Direction.deform f hn hb) Ψ = 0

theorem solves_iff (Ψ : ↥(space A h T f S)) :
    Solves Ψ ↔ Solution h ((dress A h T f S).symm Ψ) := by
  unfold Solves Solution
  simp only [gen, LinearEquiv.conj_apply_apply, EmbeddingLike.map_eq_zero_iff]

theorem solves_dress (Φ : ↥(domain f S E)) :
    Solves (dress A h T f S Φ) ↔ Solution h Φ := by
  rw [solves_iff, LinearEquiv.symm_apply_apply]

#print axioms gen_dress
#print axioms gen_off
#print axioms hypersurface
#print axioms solves_iff

end ADM.Slice.Dressed
