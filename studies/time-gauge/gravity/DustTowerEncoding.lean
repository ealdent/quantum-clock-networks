import DustHilbertSum
import DustRows

/-!
# A dense positive representation of the full filtered vector space

The coefficients along an individual tower give one energy polynomial.
Equality of represented waves consequently detects every Hamel coordinate.
-/
noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology Polynomial

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

def encode : W →ₗ[ℂ] T.Space B :=
  T.basis.constr ℂ fun p => T.place B p.1 (B.realize (Polynomial.X ^ p.2))

theorem encode_basis (i : T.Index) (n : ℕ) :
    T.encode B (T.basis (i,n)) = T.place B i (B.realize (Polynomial.X ^ n)) :=
  T.basis.constr_basis ℂ _ (i,n)

theorem encode_power (i : T.Index) (n : ℕ) :
    T.encode B ((H ^ n) (T.seed i)) = T.place B i (B.realize (Polynomial.X ^ n)) := by
  rw [← T.power, T.encode_basis]

theorem component_encode (i : T.Index) (x : W) :
    T.component B i (T.encode B x) = B.realize (T.row i x) := by
  classical
  have eq : (T.component B i).comp (T.encode B) = B.realize.comp (T.row i) := by
    apply T.basis.ext
    rintro ⟨j,n⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, T.encode_basis, T.component_place,
      T.row_basis]
    split <;> simp
  exact LinearMap.congr_fun eq x

theorem encode_injective : Function.Injective (T.encode B) := by
  intro x y h
  apply T.row_ext
  intro i
  apply B.realize_injective
  rw [← T.component_encode, ← T.component_encode, h]

theorem encode_dense : DenseRange (T.encode B) :=
  T.dense_of_places B (LinearMap.range (T.encode B)) fun i n => ⟨_, T.encode_basis B i n⟩

theorem approximants (f : T.Space B) :
    ∃ seq : ℕ → W, Tendsto (fun n => T.encode B (seq n)) atTop (𝓝 f) := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (T.encode_dense B f)
  choose seq hseq using hs
  exact ⟨seq, by simpa only [hseq]⟩

def form (x y : W) := ⟪T.encode B x, T.encode B y⟫_ℂ

theorem form_positive (x : W) (hx : x ≠ 0) : 0 < (T.form B x x).re := by
  have nz : T.encode B x ≠ 0 :=
    fun e => hx (T.encode_injective B (e.trans (map_zero _).symm))
  change 0 < RCLike.re ⟪T.encode B x, T.encode B x⟫_ℂ
  rw [inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr nz)

abbrev Core := LinearMap.range (T.encode B)

def toCore : W ≃ₗ[ℂ] T.Core B := LinearEquiv.ofInjective _ (T.encode_injective B)

theorem core_inner (x y : W) :
    ⟪T.toCore B x, T.toCore B y⟫_ℂ = T.form B x y := rfl

#print axioms encode_basis
#print axioms encode_power
#print axioms component_encode
#print axioms encode_injective
#print axioms encode_dense
#print axioms approximants
#print axioms form_positive
#print axioms core_inner
end DustEnergy.Towers
