import ModularTime.JoinWindow
import ModularTime.Residual

/-! A polynomial or stronger moment bound can be paired with
any finite range on which the winding integers stay separated. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}
variable {p : J} {a : J → ℂ} {W : ℝ → ℝ}

def usable (T : J → ℝ) (o p : J) (W : ℝ → ℝ) (b θ : ℝ) :=
  ∃ N : ℝ, separated T o p N b ∧ ∀ x : ℝ, N < |x| → 1 ≤ W x*θ

theorem remote (s : delay T o p ≠ 0) (h : ∀ x, |x| ≤ W x) (L : (J → ℂ) →L[ℝ] (J → ℝ))
    {z : ℝ} (g : 0 < z) (phase : ∀ v ∈ torus J, ∃ i,
      distanceTo F T o i v * ‖dot a v‖ ≤ z*‖B v‖) :
    Moments.controlled sample T W (usable T o p W) (penalty B) (L.comp (probe B a)) := by
  obtain ⟨K,k,d⟩ := product_control s g phase
  refine ⟨cutoff F T o p,fun ε e => ?_⟩
  let E := ε/(‖L‖+1)
  have positive : 0 < E := by unfold E;positivity
  let D := K+‖dot a‖*K/E
  have y : 0 < D := by unfold D;positivity
  refine ⟨(‖L‖+1)*D,by positivity,?_⟩
  rintro S b θ bp _ tp ⟨N,n,l⟩ u c
  let P := W u*(‖S-T‖+b*θ)
  have w := (abs_nonneg _).trans (h u)
  have wp : 0 ≤ P := by unfold P;positivity
  have w₁ : |u| * ‖S-T‖ ≤ P := mul_le_mul (h u) (le_add_of_nonneg_right
    (mul_nonneg bp.le tp)) (norm_nonneg _) w
  have w₂ (q : N < |u|) : b ≤ P := by
    unfold P
    nlinarith [mul_le_mul_of_nonneg_left (l u q) bp.le,mul_nonneg w (norm_nonneg (S-T))]
  have x := d S u c N b bp n P wp w₁ w₂
  let v := vector (S,u)
  have m := ((dot a).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _)
    (small (show v ∈ torus J from fun _ => modulus _)))
  have q := interpolation bp wp (norm_nonneg _) positive k (norm_nonneg _) m x
  apply (L.le_opNorm (probe B a (sample (S,u)))).trans
  rw [probe_apply,norm_smul,Complex.norm_conj]
  apply (mul_le_mul (le_add_of_nonneg_right zero_le_one) q (by positivity)
    (by positivity)).trans
  have r : (‖L‖+1)*E = ε := mul_div_cancel₀ _ (by positivity)
  change (‖L‖+1)*(D*(_/b)+E*P) ≤ _
  rw [mul_add,← mul_assoc,← mul_assoc (‖L‖+1) E,r,
    show ε*W u*(‖S-T‖+b*θ) = ε*P by exact mul_assoc _ _ _]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (cost B _) bp.le) (by positivity)) le_rfl

theorem unit_sample (x : Port J) : ‖sample x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  change ‖beat x.1 x.2 i j‖ ≤ _
  rw [difference]
  exact (modulus _).le

end
end ModularTime.Traces
