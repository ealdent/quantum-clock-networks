import ModularTime.MomentDates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Almost-everywhere theorem and a direct power-moment specialization.
No cutoff, separation of competing lines, or discrete rival is required. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {I : Type*} [Fintype I] {n : ℕ}

theorem generic (spectrum : range F = insert 0 μ.support)
    (simple : Function.Injective F) (i j : Dates.Sites d)
    (irr : independent (F i) (F j)) (o p q : Fin n)
    (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (many : 2*(d+1) ≤ n)
    (s : closedUnderNeg F) (ex : extremal F)
    (r : I → ℝ) (signed : Squares.signed F r) (positive : ∀ k, 0 < r k)
    (unique : Function.Injective r) (matchF : ∀ k, r k ∈ range F)
    (count : 4*Fintype.card I+1 < n) :
    ∀ᵐ T : Fin n → ℝ, ∀ V : Set (Fin n → ℝ), IsCompact V →
    (∀ S ∈ V, S o = T o ∧ S p = T p) →
    ∀ W : ℝ → ℝ, ∀ M : ℝ, 0 < M → (∀ x, |x| ≤ W x) → stable μ T o p V W M := by
  have z : 0 ∈ range F := by rw [spectrum];exact Or.inl rfl
  have nodouble (k l) : r l ≠ r k+r k := by
    obtain ⟨a,u⟩ := z
    obtain ⟨b,v⟩ := matchF k
    obtain ⟨c,w⟩ := matchF l
    have x := positive k
    intro e
    have t := ex b (by linarith) a c (by linarith)
    linarith
  have nz : F i ≠ 0 := fun e => one_ne_zero (irr 1 0 (by simp [e])).1
  filter_upwards [Comparison.generic simple many,Unwrap.generic irr o p q op oq pq,
    generic_moving F many,generic_edges simple ex many,
    Squares.generic unique positive nodouble count signed z] with T h a m e y
  intro V k f W M p' u
  exact deterministic spectrum h a m e s y nz k f p' u

def weight (p x : ℝ) := 1+|x|^p

theorem grows {p : ℝ} (l : 1 ≤ p) (x : ℝ) : |x| ≤ weight p x := by
  unfold weight
  rcases le_total |x| 1 with a|a
  · exact a.trans (le_add_of_nonneg_right (by positivity))
  exact (Real.self_le_rpow_of_one_le a l).trans (le_add_of_nonneg_left zero_le_one)

omit [IsFiniteMeasure μ] in
theorem moment {V : Set (J → ℝ)} {p : J} {m M : ℝ} (g : 1 ≤ m)
    (h : stable μ T o p V (weight m) (1+M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ V, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun x => |x|^m) ν → (∫ x, |x|^m ∂ν) ≤ M →
      ∀ N b : ℝ, 0 < N → 0 < b → b ≤ 1 → separated T o p N b →
      ‖S-T‖ ≤ C*(‖kernel ν S-kernel μ T‖/b + b/N^m) := by
  obtain ⟨C,c,w⟩ := h
  refine ⟨C,c,fun S u ν _ ok d N b a bp bu r => ?_⟩
  have j : Moments.budget (weight m) (1+M) ν := by
    refine ⟨(integrable_const _).add ok,?_⟩
    unfold weight
    rw [integral_add (integrable_const _) ok,integral_const,measureReal_univ_eq_one,one_smul]
    exact add_le_add le_rfl d
  rw [div_eq_mul_inv b]
  apply w S u ν j b (N^m)⁻¹ bp bu (by positivity)
  refine ⟨N,r,fun x y => ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact (Real.rpow_le_rpow a.le y.le (by linarith : 0 ≤ m)).trans
    (le_add_of_nonneg_left zero_le_one)

end
end ModularTime.Traces
