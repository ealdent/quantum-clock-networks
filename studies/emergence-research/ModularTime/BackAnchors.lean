import ModularTime.BackRelation

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {X : Type*}

/-- A finite list of actual preparations tests all squared overlap relations. -/
theorem anchors [FiniteDimensional ℂ H] (x : X → H) :
    ∃ (n : ℕ) (q : Fin n → X), ∀ (s : Finset X) (a : s → ℝ),
    (∀ i, ∑ j : s, a j * ‖⟪x j,x (q i)⟫_ℂ‖^2 = 0) →
    ∀ b, ∑ j : s, a j * ‖⟪x j,x b⟫_ℂ‖^2 = 0 := by
  classical
  letI : Module.Finite ℝ (H →ₗ[ℂ] H) := Module.Finite.trans ℂ _
  let D := fun b => dyad (x b)
  obtain ⟨t,sub,_,eq,_⟩ := exists_finset_span_eq_linearIndepOn ℝ (range D)
  choose p hp using fun i : t => sub i.property
  let e := Fintype.equivFin t
  refine ⟨_,fun i => p (e.symm i),?_⟩
  intro s a ha b
  have hv : D b ∈ span ℝ (t : Set (H →ₗ[ℂ] H)) := eq.symm ▸ subset_span (mem_range_self b)
  let f : (H →ₗ[ℂ] H) → ℂ := fun T => ∑ j : s, (a j:ℂ) * ⟪x j,T (x j)⟫_ℂ
  have val (i) : f (D i) = (↑(∑ j : s, a j * ‖⟪x j,x i⟫_ℂ‖^2) : ℂ) := by
    simp [f,D,dyad,outer_eval]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,← val]
  generalize D b = U at hv ⊢
  induction hv using Submodule.span_induction with
  | mem T h =>
    let i : t := ⟨T,h⟩
    have u := ha (e i)
    simp only [Equiv.symm_apply_apply] at u
    change f i.val = _
    rw [← hp i, val, u, Complex.ofReal_zero]
  | zero => simp [f]
  | add A B _ _ hA hB =>
    have he : f (A+B)=f A + f B := by
      simp [f,inner_add_right,mul_add,Finset.sum_add_distrib]
    rw [he,hA,hB,zero_add]
  | smul r A _ hA =>
    have he : f (r • A) = (r:ℂ) * f A := by
      rw [← Complex.coe_smul]
      simp only [f,LinearMap.smul_apply,inner_smul_right,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [he,hA,mul_zero]

end ModularTime.ReturnTest

