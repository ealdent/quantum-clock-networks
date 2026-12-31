import SliceDressedEquation
import SliceMultiPhysical

/-! # Transported deformation algebra for independent frames -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Transport
open Pair Sample Dressed
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)
  (A : Path E) (T : Surface → ℝ)
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

private theorem conj_br {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ[ℂ] N) (u v : Module.End ℂ M) :
    e.conj (u * v - v * u) = e.conj u * e.conj v - e.conj v * e.conj u := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearEquiv.conj_apply_apply, map_sub,
    LinearEquiv.symm_apply_apply]

def gen : Module.End ℂ ↥(space A h T (chart F i₀) S) :=
  (dress A h T (chart F i₀) S).conj (Multi.gen F i₀ P h hn hb)

def raised : Module.End ℂ ↥(space A h T (chart F i₀) S) :=
  (dress A h T (chart F i₀) S).conj (Multi.raised F i₀ P h hn hb hm hc)

/-- Transport preserves and reflects the identity on every test surface. -/
theorem bracket_iff :
    gen F i₀ P h A T hn hb * gen F i₀ P h A T hm hc -
      gen F i₀ P h A T hm hc * gen F i₀ P h A T hn hb =
      raised F i₀ P h A T hn hb hm hc ↔
    Multi.gen F i₀ P h hn hb * Multi.gen F i₀ P h hm hc -
      Multi.gen F i₀ P h hm hc * Multi.gen F i₀ P h hn hb =
      Multi.raised F i₀ P h hn hb hm hc := by
  unfold gen raised
  rw [← conj_br,EmbeddingLike.apply_eq_iff_eq]

theorem hypersurface [DecidableEq ι] (hp : ∀ i j, P i * P j = if i = j then P i else 0) :
    gen F i₀ P h A T hn hb * gen F i₀ P h A T hm hc -
      gen F i₀ P h A T hm hc * gen F i₀ P h A T hn hb =
      raised F i₀ P h A T hn hb hm hc :=
  (bracket_iff F i₀ P h A T hn hb hm hc).mpr
    (Multi.hypersurface F i₀ P h hn hb hm hc hp)

def Solves (Ψ : ↥(space A h T (chart F i₀) S)) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B),
    gen F i₀ P h A T hn hb Ψ = 0

theorem solves_iff (Ψ : ↥(space A h T (chart F i₀) S)) :
    Solves F i₀ P h A T Ψ ↔ Multi.Solution F i₀ P h ((dress A h T (chart F i₀) S).symm Ψ) := by
  unfold Solves Multi.Solution
  simp only [gen, LinearEquiv.conj_apply_apply, EmbeddingLike.map_eq_zero_iff]

theorem kernel [DecidableEq ι] (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1)
    (Ψ : ↥(space A h T (chart F i₀) S)) :
    Solves F i₀ P h A T Ψ ↔ Dressed.Solves Ψ := by
  rw [solves_iff,Dressed.solves_iff,Multi.Solution.iff_connected hh hp ht,
    ADM.Slice.Solution.iff_connected hh]

omit [CompleteSpace E] in
theorem binary {Q : Op E} (hq : Q * Q = Q) (i j : Bool) :
    Binary.weights Q i * Binary.weights Q j = if i = j then Binary.weights Q i else 0 := by
  cases i <;> cases j <;> simp [Binary.weights,mul_sub,sub_mul,hq]

omit [CompleteSpace E] in
theorem complete (Q : Op E) : ∑ i, Binary.weights Q i = 1 := by
  simp [Binary.weights]
#print axioms bracket_iff
#print axioms hypersurface
#print axioms solves_iff
#print axioms kernel
#print axioms binary
#print axioms complete

end Multi.Transport

end ADM.Slice
