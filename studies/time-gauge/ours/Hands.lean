import Compared
import Mathlib.LinearAlgebra.Quotient.Basic

/- **Hands are an output.** The page `Compared` starts from comparisons with positive lengths. This page shows that this is exactly the case in which there are hands: a larger space with an inner product, and for each clock a map into it that keeps inner products, such that the comparisons are the comparisons of these hands. So the hands and the larger space need not be given. -/
namespace Hands
open scoped InnerProductSpace ComplexConjugate
open Compared

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] {u : ι → ι → V →L[ℂ] V}

theorem form_add_right (u : ι → ι → V →L[ℂ] V) (x y z : ι → V) : form u x (y + z) = form u x y + form u x z := by
  simp [form, inner_add_right, Finset.sum_add_distrib]

theorem form_add_left (u : ι → ι → V →L[ℂ] V) (x y z : ι → V) : form u (x + y) z = form u x z + form u y z := by
  simp [form, inner_add_left, Finset.sum_add_distrib]

/-- The combinations of states and hands that have the length zero. -/
def null (u : ι → ι → V →L[ℂ] V) : Submodule ℂ (ι → V) where
  carrier := {x | ∀ y, form u y x = 0}
  add_mem' {a b} ha hb y := by rw [form_add_right, ha y, hb y, add_zero]
  zero_mem' y := by simp [form]
  smul_mem' c x hx y := by rw [form_smul_right, hx y, mul_zero]

theorem _root_.Compared.Sound.symm (h : Sound u) (x y : ι → V) : conj (form u y x) = form u x y := h.core.conj_inner_symm x y

theorem _root_.Compared.Sound.left (h : Sound u) {x : ι → V} (hx : x ∈ null u) (y : ι → V) : form u x y = 0 := by
  rw [← h.symm, hx y, map_zero]

/-- The combinations of states and hands, with those of length zero taken out. -/
def Space (u : ι → ι → V →L[ℂ] V) : Type _ := (ι → V) ⧸ null u

instance : AddCommGroup (Space u) := inferInstanceAs (AddCommGroup ((ι → V) ⧸ null u))

instance : Module ℂ (Space u) := inferInstanceAs (Module ℂ ((ι → V) ⧸ null u))

/-- A combination as an element of this space. -/
def mk (u : ι → ι → V →L[ℂ] V) : (ι → V) →ₗ[ℂ] Space u := (null u).mkQ

theorem ind {p : Space u → Prop} (h : ∀ x, p (mk u x)) (a : Space u) : p a := Submodule.Quotient.induction_on (null u) a h

/-- The inner product on this space. -/
noncomputable def inner (h : Sound u) (a b : Space u) : ℂ :=
  Quotient.liftOn₂' (s₁ := (null u).quotientRel) (s₂ := (null u).quotientRel) a b (form u) fun x y x' y' hx hy => by
    have hx' : x - x' ∈ null u := (Submodule.quotientRel_def (null u)).mp hx
    have hy' : y - y' ∈ null u := (Submodule.quotientRel_def (null u)).mp hy
    have e1 : form u x y - form u x' y = 0 := by rw [← form_sub_left]; exact h.left hx' y
    have e2 : form u x' y - form u x' y' = 0 := by rw [← form_sub_right]; exact hy' x'
    linear_combination e1 + e2

theorem inner_mk (h : Sound u) (x y : ι → V) : inner h (mk u x) (mk u y) = form u x y := rfl

/-- The comparisons give a true inner product once the combinations of length zero are taken out. -/
noncomputable def core (h : Sound u) : InnerProductSpace.Core ℂ (Space u) where
  inner := inner h
  conj_inner_symm a b := by
    induction a using ind with | _ x => ?_
    induction b using ind with | _ y => ?_
    exact h.symm x y
  re_inner_nonneg a := by
    induction a using ind with | _ x => ?_
    exact h.positive x
  add_left a b c := by
    induction a using ind with | _ x => ?_
    induction b using ind with | _ y => ?_
    induction c using ind with | _ z => ?_
    exact form_add_left u x y z
  smul_left a b r := by
    induction a using ind with | _ x => ?_
    induction b using ind with | _ y => ?_
    exact form_smul_left u r x y
  definite a := by
    induction a using ind with | _ x => ?_
    intro e
    refine (Submodule.Quotient.mk_eq_zero _).mpr fun y => ?_
    have c := h.schwarz y x
    have e' : form u x x = 0 := e
    rw [e', Complex.zero_re, mul_zero] at c
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c (sq_nonneg _)))

/-- **Comparisons with positive lengths are comparisons of hands, and the other way round.** The comparisons are sound if and only if there is a space `W` with an inner product, and for each clock a linear map `hand i` from the states into `W` that keeps inner products, such that `u i j` is the comparison of `hand i` with `hand j`. -/
theorem exist [DecidableEq ι] (u : ι → ι → V →L[ℂ] V) :
    Sound u ↔ ∃ (W : Type (max u_1 u_2)) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (hand : ι → V →ₗ[ℂ] W),
      (∀ i x y, ⟪hand i x, hand i y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ ∀ i j x y, ⟪hand i x, hand j y⟫_ℂ = ⟪x, u i j y⟫_ℂ := by
  constructor
  · intro h
    letI : NormedAddCommGroup (Space u) := (core h).toNormedAddCommGroup
    letI : InnerProductSpace ℂ (Space u) := InnerProductSpace.ofCore (core h)
    refine ⟨Space u, inferInstance, inferInstance, fun i => mk u ∘ₗ LinearMap.single ℂ (fun _ => V) i, fun i x y => ?_, fun i j x y => ?_⟩
    · have : form u (put i x) (put i y) = ⟪x, y⟫_ℂ := by rw [form_single, h.self, ContinuousLinearMap.one_apply]
      exact this
    · exact form_single u i j x y
  · rintro ⟨W, _, _, hand, keeps, compare⟩
    exact of_hands hand keeps compare

section copies
variable {κ : Type*} [Fintype κ]

theorem form_sum_left (u : ι → ι → V →L[ℂ] V) (X : κ → ι → V) (y : ι → V) : form u (∑ a, X a) y = ∑ a, form u (X a) y := by
  classical
  refine Finset.induction_on (Finset.univ : Finset κ) (by simp [form]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_left, ih]

theorem form_sum_right (u : ι → ι → V →L[ℂ] V) (x : ι → V) (Y : κ → ι → V) : form u x (∑ a, Y a) = ∑ a, form u x (Y a) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset κ) (by simp [form]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_right, ih]

/-- **Any clock may be counted several times.** If the comparisons of the clocks are sound, so are the comparisons of any list of things each of which is one of the clocks. -/
theorem _root_.Compared.Sound.pull [DecidableEq ι] (h : Sound u) (f : κ → ι) : Sound (fun a b => u (f a) (f b)) where
  self a := h.self _
  back a b := h.back _ _
  positive x := by
    have e : form (fun a b => u (f a) (f b)) x x = form u (∑ a, put (f a) (x a)) (∑ b, put (f b) (x b)) := by
      rw [form_sum_left]
      simp only [form_sum_right, form_single]
      rfl
    rw [e]
    exact h.positive _

/-- A copy of clock `k` can be added to the clocks as a further thing, and the comparisons stay sound. So `Compared.needed` has cases. -/
theorem copy [DecidableEq ι] (h : Sound u) (k : ι) : Sound (fun a b : Option ι => u (a.getD k) (b.getD k)) := h.pull _
end copies

/-- **One of the clocks shows what all of them show.** Some clock `k` agrees with the clocks on average at least as well as the pairs of clocks agree. With `Compared.needed` this is the criterion in comparisons alone: a thing can be added that agrees with the clocks with a strength `s` only if the pairs agree with `s²`, and if the pairs agree with `c`, a copy of one of the clocks is such a thing with the strength `c`. -/
theorem reached [Nonempty ι] (u : ι → ι → V →L[ℂ] V) (Ψ : V) : ∃ k, agreement u Ψ ≤ ((Fintype.card ι : ℂ)⁻¹ * ∑ j, ⟪Ψ, u k j Ψ⟫_ℂ).re := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e : ∀ k, ((Fintype.card ι : ℂ)⁻¹ * ∑ j, ⟪Ψ, u k j Ψ⟫_ℂ).re = (Fintype.card ι : ℝ)⁻¹ * ∑ j, (⟪Ψ, u k j Ψ⟫_ℂ).re := fun k => by
    rw [show (Fintype.card ι : ℂ)⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset ι)) Finset.univ_nonempty
    (f := fun _ => agreement u Ψ) (g := fun k => ((Fintype.card ι : ℂ)⁻¹ * ∑ j, ⟪Ψ, u k j Ψ⟫_ℂ).re) (le_of_eq (by
      simp only [e, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, agreement]
      field_simp))
  exact ⟨k, hk⟩

#print axioms form_add_right
#print axioms form_add_left
#print axioms _root_.Compared.Sound.symm
#print axioms _root_.Compared.Sound.left
#print axioms ind
#print axioms inner_mk
#print axioms exist
#print axioms form_sum_left
#print axioms form_sum_right
#print axioms _root_.Compared.Sound.pull
#print axioms copy
#print axioms reached
end Hands
