import TransverseMetric
import Horizon

/-!
# Realizing the hypotheses with no assumed motions

The spatial rate is exponential in one coordinate. Its translated lapses span
one line, so there is still just one independent energy constraint.
-/
namespace Transverse

open Stretched Lengths

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : E → J →ₗᵢ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J} {k : E →ₗ[ℝ] ℝ}

/-- The line spanned by one exponential lapse. -/
def line (k : E →ₗ[ℝ] ℝ) : Set (E → ℝ) :=
  {N | ∀ x, N x = N 0 * Real.exp (-k x)}

/-- On this line the value at the origin gives the scalar multiplying
the energy constraint. -/
def family (V : ℝ → J →ₗᵢ[ℂ] J) (N : E → ℝ) (s : ℝ) := V (N 0 * s)

theorem realizes (p : Shifts T V k) :
    Everywhere.Constraints (line k) (family V) ∧
    (∀ x, Everywhere.Flow (line k) (family V)
      (fun t y => y + t • x) (fun _ _ => 1) (along T x)) ∧
    (fun x => Real.exp (-k x)) ∈ line k ∧ family V (fun x => Real.exp (-k x)) = V := by
  refine ⟨⟨fun N _ => ⟨fun z => ?_, fun s t z => ?_, fun z => ?_⟩,
    fun N _ c _ s => ?_⟩, fun x => ⟨p.line x, ?_⟩, ?_, ?_⟩
  · unfold family; rw [mul_zero, p.energy.none]
  · unfold family; rw [mul_add, p.energy.add]
  · exact (p.energy.cont z).comp (f := fun s => N 0 * s) (by fun_prop)
  · unfold family; congr 1; ring
  · intro N hn t s z
    unfold along family
    beta_reduce
    rw [p.scale, one_mul, zero_add, hn ((-t) • x), map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, neg_mul, neg_neg]
    congr 2; ring
  · intro x
    simp
  · ext s z
    simp [family]

/-- Translations generate no independent lapse here. They act on this
whole line by the same scalar. -/
theorem translated {N : E → ℝ} (hn : N ∈ line k) (x : E) :
    (fun y => N (y - x)) = (fun y => Real.exp (k x) * N y) ∧
      (fun y => N (y - x)) ∈ line k := by
  have eq : (fun y => N (y - x)) = (fun y => Real.exp (k x) * N y) := by
    ext y
    rw [hn (y - x), hn y, map_sub, neg_sub, sub_eq_add_neg, Real.exp_add]
    ring
  rw [eq]
  exact ⟨rfl, fun y => by beta_reduce; rw [hn y, mul_assoc]⟩

/-- The one-generator modular law cannot be imposed independently for
two different slopes on the same nonzero functional. This is a limitation
of iterating the construction, not a no-go theorem for a larger group. -/
theorem one_rate {D : Submodule ℂ J} {ψ : D →ₗ[ℂ] ℂ}
    {W : ℝ → J →ₗᵢ[ℂ] J} {r : E →ₗ[ℝ] ℝ}
    (p : Joint T V k D ψ) (q : Joint T W r D ψ) : k = r := by
  obtain ⟨d, nd⟩ : ∃ d, ψ d ≠ 0 := by
    by_contra! no
    exact p.some (LinearMap.ext no)
  ext x
  obtain ⟨_, a⟩ := p.shift x d
  obtain ⟨_, b⟩ := q.shift x d
  have e : Real.exp (k x / 2) = Real.exp (r x / 2) :=
    Complex.ofReal_injective (mul_right_cancel₀ nd (a.symm.trans b))
  exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp (Real.exp_injective e)

end Transverse

namespace Transverse.Regular
open Stretched Lengths MeasureTheory

/-- An explicit nontrivial affine pair. In the rapidity variable `u`,
one action translates `u` and the other multiplies by `exp(-i s exp u)`. -/
theorem seed :
    ∃ (J : Type) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J)
      (_ : CompleteSpace J) (U V : ℝ → J →ₗᵢ[ℂ] J),
      Stretches U V 1 ∧ ∃ s z, V s z ≠ z := by
  obtain ⟨J, j, cl, dense⟩ := Founded.room (Fin 1)
  have : CompleteSpace J := cl.completeSpace_coe
  have co : Continuous (fun _ : Fin 1 → ℝ => (1 : ℝ)) := continuous_const
  obtain ⟨U, V, h, _, hv⟩ := Horizon.particle (0 : Fin 1) co (fun _ _ => rfl) j dense
  obtain ⟨s, f, hf⟩ := Horizon.moving (0 : Fin 1) co ⟨0, one_ne_zero⟩
  exact ⟨J, inferInstance, inferInstance, inferInstance, U, V, h, s, j f,
    fun e => hf (j.injective ((hv s f).symm.trans e))⟩

/-- Identical axis and energy, but the two full translation laws give
opposite answers. No motions or test spaces are postulated. -/
theorem twins_exist :
    ∃ (J : Type) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J)
      (_ : CompleteSpace J) (U V : ℝ → J →ₗᵢ[ℂ] J) (h : Stretches U V 1)
      (A B : E → J →ₗᵢ[ℂ] J), Shifts A V rate ∧ Shifts B V rate ∧
      along A axis = U ∧ along B axis = U ∧
      (∃ ψ : Clear U h.second →ₗ[ℂ] ℂ, Joint A V rate _ ψ ∧ BoundedBy (left U h.second) ψ) ∧
      ∀ (D : Submodule ℂ J) (ψ : D →ₗ[ℂ] ℂ), ¬ Joint B V rate D ψ := by
  obtain ⟨J, n, i, cp, U, V, h, moves⟩ := seed
  let m : E →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 2)) ∘ₗ (LinearMap.snd ℝ ℝ H)
  exact ⟨J, n, i, cp, U, V, h, contrast h moves (show rate axis = 1 from rfl)
    (show m axis = 0 from rfl) (show rate (side 1) = 0 from rfl) (show m (side 1) = 1 from rfl)⟩

/-- There is a concrete model of all three flat translations with a
positive group-averaged physical space and no nonzero joint functional
bounded in the old norm, even on an invariant subdomain. -/
theorem example_exists :
    ∃ (J : Type) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J)
      (_ : CompleteSpace J) (U V : ℝ → J →ₗᵢ[ℂ] J) (h : Stretches U V 1),
      (∃ s z, V s z ≠ z) ∧ Separation (laws h) axis side volume ∧
      Metric.PositiveSpace (laws h) axis side volume weight (LinearMap.range (left U h.second)) ∧
      Everywhere.Constraints (line rate) (family (J := room J) (energy V)) ∧
      (∀ x, Everywhere.Flow (line rate) (family (J := room J) (energy V))
        (fun t y => y + t • x) (fun _ _ => 1) (along (J := room J) (shifts U) x)) ∧
      (fun x => Real.exp (-rate x)) ∈ line rate ∧
      family (J := room J) (energy V) (fun x => Real.exp (-rate x)) = energy V := by
  obtain ⟨J, n, i, cp, U, V, h, moves⟩ := seed
  exact ⟨J, n, i, cp, U, V, h, moves, separation h moves, positive_space h moves, realizes (laws h)⟩

#print axioms realizes
#print axioms translated
#print axioms one_rate
#print axioms seed
#print axioms twins_exist
#print axioms example_exists
end Transverse.Regular
