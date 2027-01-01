import LapseOneMoment

/-! # From the moment recurrence to quantitative bounds on concentration -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b d : Ω → ℝ} {f g u v : ℝ → ℝ}

/-- The data involve only the one-dimensional pushforward through a. -/
structure Moments (μ : Measure Ω) (a b d : Ω → ℝ) : Prop where
  var : Variable a
  left : Integrable b μ
  right : Integrable d μ
  relation : ∀ k : ℕ, (∫ z, a z ^ k * b z ∂μ) =
    (k:ℝ) * ∫ z, a z ^ (k-1) * d z ∂μ

variable (h : Moments μ a b d)
include h

theorem Moments.full (p : Poly f g) (k : ℕ) :
    moment μ a b k f =
      moment μ a d k g + (k:ℝ) * moment μ a d (k-1) f := by
  induction p generalizing k with
  | const c =>
    have hc (t : Ω → ℝ) (j : ℕ) (y : ℝ) :
        moment μ a t j (fun _ => y) = y * ∫ z, (a z)^j * t z ∂μ := by
      unfold moment weighted
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hc,hc,hc,h.relation]
    ring
  | add p q hp hq =>
    obtain ⟨p₁,p₂⟩ := p.defined h.var h.right
    obtain ⟨q₁,q₂⟩ := q.defined h.var h.right
    rw [moment_add (p.defined h.var h.left).1 (q.defined h.var h.left).1,
      hp,hq,moment_add p₂ q₂,moment_add p₁ q₁]
    ring
  | shift p hp =>
    obtain ⟨p₁,p₂⟩ := p.defined h.var h.right
    rw [moment_shift,hp,moment_add p₁ p₂.shift,moment_shift,moment_shift,Nat.add_sub_cancel]
    cases k with
    | zero => simp [add_comm]
    | succ n => rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]; ring

theorem Moments.formula (p : Poly f g) :
    (∫ z, f (a z) * b z ∂μ) = ∫ z, g (a z) * d z ∂μ := by
  simpa only [moment,weighted,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] using h.full p 0

theorem Moments.clamped (n : ℕ) :
    (∫ z, slope (n^2) (a z) * d z ∂μ) * n ≤ 2 * ∫ z, |b z| ∂μ := by
  rw [← h.formula (clamp_poly _),← integral_mul_const,← integral_const_mul]
  have hf := ((clamp_poly (n^2)).defined h.var h.left).1 0
  have he : Integrable (fun z => clamp (n^2) (a z) * b z) μ := by
    unfold weighted at hf
    simpa only [pow_zero,one_mul] using hf
  refine integral_mono (he.mul_const _) (h.left.abs.const_mul _) (fun z => ?_)
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (test_bound (h.var.bound z) n) (abs_nonneg _)
#print axioms Moments.full
#print axioms Moments.formula
#print axioms Moments.clamped

end ADM.LapseShell.One
