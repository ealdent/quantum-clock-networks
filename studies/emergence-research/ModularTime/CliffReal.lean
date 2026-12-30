import ModularTime.CliffGram

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
attribute [local instance] realSpace
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Module.Finite ℝ V]
  {R : I → Op H} {C : I → I → ℝ} {g : H} {n : ℕ}

theorem rank_bound {f : I → V}
    (h : ∀ i j, ⟪R i g,R j g⟫_ℝ = ⟪f i,f j⟫_ℝ) :
    Module.Finite ℂ (firstSpace R g) ∧
    Module.finrank ℂ (firstSpace R g) ≤ Module.finrank ℝ V := by
  classical
  let e := linearIndepOn_empty ℝ f
  let d : (∅:Set I) ⊆ univ := empty_subset _
  let B := e.extend d
  have a : LinearIndependent ℝ (fun j : B => f j) := e.linearIndepOn_extend d
  letI : Finite B := a.finite
  letI : Fintype B := Fintype.ofFinite _
  let X := fun i => R i g
  have u : firstSpace R g = span ℂ (X '' B) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact transport (X := X) (f := f) (S := B) h i
        (e.image_subset_span_image_extend d (mem_image_of_mem f (mem_univ i)))
    · exact span_mono (image_subset_range _ _)
  rw [u,image_eq_range]
  exact ⟨Module.Finite.span_of_finite _ (finite_range _),
    (finrank_range_le_card (R:=ℂ) (fun i : B => X i)).trans a.fintype_card_le_finrank⟩

/-- The transition table itself can supply a rank certificate. The
candidate Gram vectors need only be real. No nondegeneracy, topology,
purity of energy signs or Hilbert space dimension bound is used. -/
theorem from_predictions (a : ∀ i, Bit (R i)) (unit : ‖g‖=1)
    (sym : ∀ i j, C i j = C j i) (other : ∀ i, ∃ k, R k = -R i ∧ ∀ j, C k j = -C i j)
    (f : I → V) (reps : ∀ i j, C i j = ⟪f i,f j⟫_ℝ) (size : Module.finrank ℝ V ≤ n+2)
    (ok : ∀ l, List.length l ≤ n+3 → ‖branch R g l‖^2 = record C l)
    (l : List I) : ‖branch R g l‖^2 = record C l := by
  have u : AlgebraOn R g C n := truncated a sym other ok
  obtain ⟨fin,z⟩ := rank_bound (R := R) (g := g) (f := f)
    (fun i j => (gram a unit u i j).trans (reps i j))
  exact certify a unit sym other (z.trans size) ok l

end ModularTime.Clifford

