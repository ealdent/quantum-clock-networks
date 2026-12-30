import ModularTime.Avoid

/-! Convert the product estimate and the integer separation check
to a pointwise bound on the vector-valued observable R. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}
variable {p : J} {N b θ : ℝ} {a : J → ℂ}

theorem interpolation {b P M E K x y : ℝ} (bp : 0 < b) (p : 0 ≤ P)
    (m : 0 ≤ M) (e : 0 < E) (k : 0 < K) (x0 : 0 ≤ x)
    (l : y ≤ M) (q : b*y ≤ K*(x+P)) :
    y*x ≤ (K+M*K/E)*(x^2/b)+E*P := by
  have z := mul_le_mul_of_nonneg_right q (div_nonneg x0 bp.le)
  have eq : b*y*(x/b)=y*x := by field_simp
  rw [eq] at z
  rcases le_total (K*x) (E*b) with u|u
  · apply z.trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left u (mul_nonneg p e.le),mul_nonneg
      (mul_nonneg m k.le) (sq_nonneg x)]
  have v : M*x ≤ M*K/E*(x^2/b) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left u (mul_nonneg m x0)]
  exact (mul_le_mul_of_nonneg_right l x0).trans (v.trans
    (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left k.le) (by positivity))
      (le_add_of_nonneg_right (mul_nonneg e.le p))))

theorem product_control (s : delay T o p ≠ 0)
    {z : ℝ} (g : 0 < z) (phase : ∀ v ∈ torus J, ∃ i,
      distanceTo F T o i v*‖dot a v‖ ≤ z*‖B v‖) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : J → ℝ, ∀ u : ℝ, cutoff F T o p ≤ |u| →
      ∀ (N b : ℝ), 0 < b → separated T o p N b →
      ∀ P : ℝ, 0 ≤ P → |u| * ‖S-T‖ ≤ P → (N < |u| → b ≤ P) →
      b*‖dot a (vector (S,u))‖ ≤ K*(‖B (vector (S,u))‖+P) := by
  let K := (‖T‖+1)*(4*π*‖dot a‖+z)+‖dot a‖
  refine ⟨K,by unfold K;positivity,fun S u c N b bp l P q f d => ?_⟩
  let v := vector (S,u)
  have t : v ∈ torus J := fun _ => modulus _
  have m := ((dot a).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) (small t))
  have y : ‖dot a‖ ≤ K := le_add_of_nonneg_left (by positivity)
  have j : P ≤ ‖B v‖+P := le_add_of_nonneg_left (norm_nonneg _)
  rcases lt_or_ge N |u| with e|e
  · rw [mul_comm b]
    exact mul_le_mul (m.trans y) ((d e).trans j) bp.le ((norm_nonneg _).trans y)
  obtain ⟨i,a₀⟩ := phase _ t
  have u₀ := arithmetic s l i S c e
  apply (mul_le_mul_of_nonneg_right u₀ (norm_nonneg _)).trans
  rw [mul_assoc,add_mul (4*π*_),mul_assoc (4*π)]
  have h := mul_le_mul f m (norm_nonneg _) q
  have v₀ := add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*π)) a₀
  apply (mul_le_mul_of_nonneg_left v₀ (by positivity : 0 ≤ ‖T‖+1)).trans
  unfold K
  change _ ≤ _*(‖B v‖+P)
  nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ ‖T‖+1)
    (by positivity : 0 ≤ 4*π*‖dot a‖)) (norm_nonneg (B v)),
    mul_nonneg (by positivity : 0 ≤ (‖T‖+1)*z) q,
    mul_nonneg (norm_nonneg (dot a)) (by positivity : 0 ≤ ‖B v‖+P)]

end
end ModularTime.Traces
