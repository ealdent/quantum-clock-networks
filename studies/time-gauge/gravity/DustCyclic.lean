import DustDense
import DustMultiply

/-!
# A cyclic polynomial sector and its Hilbert completion

Only linear independence and the shift relation on the sequence
are inputs. No scalar product or topology on the original wave space
is presumed. The band specifies the new positive form on the span.
-/

noncomputable section
namespace DustEnergy
open MeasureTheory Filter Set
open scoped Polynomial InnerProductSpace Topology

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ψ : ℕ → W}

abbrev Cyclic (ψ : ℕ → W) := Submodule.span ℂ (range ψ)

def power (ψ : ℕ → W) (n : ℕ) : Cyclic ψ :=
  ⟨ψ n, Submodule.subset_span (mem_range_self n)⟩

/-- The unique finite coefficient expansion in the original vectors,
    interpreted as a polynomial. -/
def coordinates (hi : LinearIndependent ℂ ψ) : Cyclic ψ ≃ₗ[ℂ] ℂ[X] :=
  hi.linearCombinationEquiv.symm.trans (Polynomial.toFinsuppIsoLinear ℂ).symm

variable (B : Band) (hi : LinearIndependent ℂ ψ)

theorem coordinates_power (n : ℕ) : coordinates hi (power ψ n) = Polynomial.X ^ n := by
  change (Polynomial.toFinsuppIsoLinear ℂ).symm (hi.repr (power ψ n)) = _
  rw [hi.repr_eq_single n _ rfl, Polynomial.X_pow_eq_monomial]
  exact Polynomial.ofFinsupp_single n 1

def encode : Cyclic ψ →ₗ[ℂ] B.Space :=
  B.realize.comp (coordinates hi).toLinearMap

theorem encode_injective : Function.Injective (encode B hi) :=
  B.realize_injective.comp (coordinates hi).injective

theorem encode_dense : DenseRange (encode B hi) := by
  refine Dense.mono ?_ B.realize_dense
  rintro _ ⟨p,h⟩
  exact ⟨(coordinates hi).symm p, by
      change B.realize (coordinates hi ((coordinates hi).symm p)) = _
      rwa [LinearEquiv.apply_symm_apply]⟩

theorem encode_power (n : ℕ) :
    encode B hi (power ψ n) = B.realize (Polynomial.X ^ n) :=
  congrArg B.realize (coordinates_power hi n)

/-- For arbitrary finitely supported coefficients this is exactly
    the L² class of the ordinary energy polynomial. -/
theorem encode_combination (c : ℕ →₀ ℂ) :
    ⇑(encode B hi (hi.linearCombinationEquiv c)) =ᵐ[B.μ]
      fun x => ∑ n ∈ c.support, c n * B.coordinate x ^ n := by
  change ⇑(B.realize (coordinates hi (hi.linearCombinationEquiv c))) =ᵐ[B.μ] _
  unfold coordinates
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine (B.realize_ae _).trans (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Polynomial.eval_eq_sum]
  rfl

/-- Equip the old span with the positive form pulled back from energy space. -/
def form (x y : Cyclic ψ) : ℂ := ⟪encode B hi x, encode B hi y⟫_ℂ

theorem form_positive (x : Cyclic ψ) (hx : x ≠ 0) : 0 < (form B hi x x).re := by
  have nz : encode B hi x ≠ 0 :=
    fun he => hx ((encode_injective B hi) (he.trans (map_zero _).symm))
  change 0 < RCLike.re ⟪encode B hi x, encode B hi x⟫_ℂ
  rw [inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr nz)

/-- The represented polynomial core with its actual inherited inner product. -/
abbrev Core := LinearMap.range (encode B hi)

def toCore : Cyclic ψ ≃ₗ[ℂ] Core B hi := LinearEquiv.ofInjective _ (encode_injective B hi)

theorem core_inner (x y : Cyclic ψ) : ⟪toCore B hi x, toCore B hi y⟫_ℂ = form B hi x y :=
  rfl

theorem approximants (f : B.Space) :
    ∃ seq : ℕ → Cyclic ψ, Tendsto (fun n => encode B hi (seq n)) atTop (𝓝 f) := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (encode_dense B hi f)
  choose seq hseq using hs
  exact ⟨seq, by simpa only [hseq]⟩

variable (H : Module.End ℂ W) (hs : ∀ n, H (ψ n) = ψ (n + 1))
include hs in
theorem invariant : ∀ x ∈ Cyclic ψ, H x ∈ Cyclic ψ := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    rw [hs]
    exact (power ψ _).property
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

def restricted (hs : ∀ n, H (ψ n) = ψ (n + 1)) : Module.End ℂ (Cyclic ψ) :=
  H.restrict (invariant H hs)

theorem restricted_power (n : ℕ) : restricted H hs (power ψ n) = power ψ (n + 1) :=
  Subtype.ext (hs n)

theorem intertwines (x : Cyclic ψ) :
    encode B hi (restricted H hs x) = B.energy (encode B hi x) := by
  have h : (encode B hi).comp (restricted H hs) = B.energy.toLinearMap.comp (encode B hi) := by
    apply (Module.Basis.span hi).ext
    intro n
    have e : (Module.Basis.span hi) n = power ψ n := Subtype.ext (Module.Basis.span_apply hi n)
    rw [e, LinearMap.comp_apply, LinearMap.comp_apply, restricted_power, encode_power, encode_power,
      ContinuousLinearMap.coe_coe, B.energy_realize, pow_succ']
  exact DFunLike.congr_fun h x

theorem symmetric (x y : Cyclic ψ) :
    form B hi (restricted H hs x) y = form B hi x (restricted H hs y) := by
  rw [form, form, intertwines, intertwines]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp B.energy_selfAdjoint _ _

theorem unique_extension (A : B.Space →L[ℂ] B.Space)
    (hA : ∀ x, A (encode B hi x) = encode B hi (restricted H hs x)) : A = B.energy := by
  have e : ⇑A = ⇑B.energy :=
    (encode_dense B hi).equalizer A.continuous B.energy.continuous
      (funext fun x => (hA x).trans (intertwines B hi H hs x))
  exact DFunLike.coe_injective e

#print axioms coordinates_power
#print axioms encode_injective
#print axioms encode_dense
#print axioms encode_combination
#print axioms form_positive
#print axioms core_inner
#print axioms approximants
#print axioms invariant
#print axioms intertwines
#print axioms symmetric
#print axioms unique_extension
end DustEnergy
