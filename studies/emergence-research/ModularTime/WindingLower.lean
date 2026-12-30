import ModularTime.WindingMass

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory Filter
variable {t B h ρ u v w d ε : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem intLoss (μ : Measure ℝ) [IsProbabilityMeasure μ] (t u v : ℝ) :
    Integrable (fun f => loss t (f*u) (f*v)) μ ∧
    (∫ f, loss t (f*u) (f*v) ∂μ) =
      2-2*C t*entry μ v-2*S t*entry μ (v-u)+2*C t*S t*entry μ u := by
  have p : Integrable (fun f => 2-2*C t*C (f*v)) μ :=
    (integrable_const _).sub ((cint μ v).const_mul _)
  have q : Integrable (fun f => 2-2*C t*C (f*v)-2*S t*C (f*(v-u))) μ :=
    p.sub ((cint μ (v-u)).const_mul _)
  unfold loss entry
  simp only [← mul_sub]
  refine ⟨q.add ((cint μ u).const_mul _),?_⟩
  rw [integral_add q ((cint μ u).const_mul _), integral_sub p ((cint μ (v-u)).const_mul _),
    integral_sub (integrable_const _) ((cint μ v).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  simp

private lemma cc (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ ε) : |x*y| ≤ ε := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

theorem lossBound (a : |entry μ u| ≤ ε) (b : |entry μ v - C t| ≤ ε)
    (c : |entry μ (v-u) - S t| ≤ ε) : (∫ f, loss t (f*u) (f*v) ∂μ) ≤ 6*ε := by
  have l := (abs_le.mp (cc _ _ (bc t) b)).1
  have m := (abs_le.mp (cc _ _ (bs t) c)).1
  have r := (abs_le.mp (cc _ _ (bc t) (cc _ _ (bs t) a))).2
  rw [(intLoss _ _ _ _).2]
  linarith [circle t]

/-- A penalty of small mean can pay for an unrestricted high-frequency tail.
    The two edges from the fourth setting need only be within 1/8 of zero. -/
theorem five (s : Scale t B ρ h) (a : |entry μ u| ≤ ε)
    (b : |entry μ v-C t| ≤ ε) (c : |entry μ (v-u)-S t| ≤ ε)
    (p : |entry μ d| ≤ 1/8) (q : |entry μ (d-u)| ≤ 1/8)
    {w : ℝ → ℝ} (wi : Integrable w μ) (wn : ∀ᵐ f ∂μ, 0 ≤ w f)
    (wm : (∫ f, w f ∂μ) ≤ 1/16) (cover : ∀ᵐ f ∂μ, w f < 1 → limited B u v d f) :
    tol t h ^ 2 / 96 < ε := by
  have pt : 0 < tol t h := by
    unfold tol
    exact div_pos (mul_pos s.angle s.positive) (by norm_num)
  let A := fun f => loss t (f*u) (f*v) / tol t h ^ 2 + w f
  have j : Integrable (fun f => loss t (f*u) (f*v) / tol t h ^ 2) μ :=
    (intLoss μ t u v).1.div_const _
  have r : ∀ f, 0 ≤ loss t (f*u) (f*v) / tol t h ^ 2 := fun _ =>
    div_nonneg (nonneg _ _ _) (sq_nonneg _)
  have z : ∀ᵐ f ∂μ, A f < 1 → good t B h u v d f := by
    filter_upwards [cover,wn] with f hf he
    unfold A
    intro ht
    refine ⟨hf (by linarith [r f]),?_⟩
    exact ((div_le_one (by positivity : 0 < tol t h ^2)).mp (by linarith))
  have o := obstruction s p q (A := A) (j.add wi) (by
    filter_upwards [wn] with f hf
    exact add_nonneg (r f) hf) z
  unfold A at o
  rw [integral_add j wi, integral_div] at o
  have k : 1/16 < (∫ f, loss t (f*u) (f*v) ∂μ) / tol t h ^ 2 := by linarith
  rw [lt_div_iff₀ (by positivity : 0 < tol t h ^ 2)] at k
  linarith [lossBound a b c]

end ModularTime.Windings

