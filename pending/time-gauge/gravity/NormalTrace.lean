import NormalForce
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp

/-! # A regulator-independent trace obstruction from three weak equations -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A lower bound survives even on modes with large field values on the normal image. -/
theorem trace_bound {q f z h ω : ℝ} (ho : 1 ≤ ω) (hh : 0 ≤ h)
    (hu : 1 ≤ 4 * (q^3 * f + q^2 * h + q * z)) :
    1/ω ≤ 4 * (2+h) * (q^2 + z^2 + f^2 / ω^4) := by
  have op : 0 < ω := by linarith
  let r := f / ω^2
  let s := q^2 + z^2 + r^2
  have hn : 0 ≤ s := by unfold s; positivity
  have hs : s = q^2 + z^2 + f^2 / ω^4 := by
    unfold s r
    rw [div_pow,← pow_mul]
  rw [← hs,div_le_iff₀ op]
  have lo : s ≤ ω*s := le_mul_of_one_le_left hn ho
  have lb : 0 ≤ ω*s := by positivity
  have a : q^2 ≤ s := by unfold s; nlinarith [sq_nonneg z,sq_nonneg r]
  have b : q*r ≤ s := by unfold s; nlinarith [sq_nonneg (q-r),sq_nonneg z,sq_nonneg r,sq_nonneg q]
  have c : q*z ≤ s := by unfold s; nlinarith [sq_nonneg (q-z),sq_nonneg r,sq_nonneg z,sq_nonneg q]
  have d : q^3*f ≤ (ω*s)^2 := by
    calc
      q^3*f = ω^2 * (q^2*(q*r)) := by unfold r; field_simp
      _ ≤ ω^2 * (s*s) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left b (sq_nonneg q)).trans
          (mul_le_mul_of_nonneg_right a hn)) (sq_nonneg ω)
      _ = _ := by ring
  by_cases hsmall : ω*s ≤ 1
  · have dl := d.trans (show (ω*s)^2 ≤ ω*s by nlinarith)
    linarith only [hu,dl,mul_le_mul_of_nonneg_right (a.trans lo) hh,c.trans lo]
  · linarith only [hsmall,mul_nonneg lb hh]

variable {J : D →ₗ[ℂ] E} {H Q P : Module.End ℂ D} {x : D} {F : E}

theorem Mode.trace (m : Mode J H Q P x F) {ω : ℝ} (ho : 1 ≤ ω) :
    1/ω ≤ 4 * (2+‖J (H x)‖) *
      (‖J (Q x)‖^2 + ‖J (Q (H x))‖^2 + ‖F‖^2 / ω^4) :=
  trace_bound ho (norm_nonneg _) m.force_width

theorem trace_condition {ι : Type*} {A B : ι → Module.End ℂ D} {R : ι → E}
    (m : ∀ i, Mode J H (A i) (B i) x (R i))
    {ω w : ι → ℝ} (ho : ∀ i, 1 ≤ ω i) (hw : ∀ i, 0 ≤ w i)
    (hq : Summable fun i => w i * ‖J (A i x)‖^2)
    (hz : Summable fun i => w i * ‖J (A i (H x))‖^2)
    (hf : Summable fun i => w i * (‖R i‖^2 / (ω i)^4)) :
    Summable fun i => w i / ω i := by
  refine Summable.of_nonneg_of_le (fun i => div_nonneg (hw i) (by linarith [ho i])) ?_
    (((hq.add hz).add hf).mul_left (4 * (2+‖J (H x)‖)))
  intro i
  have e := mul_le_mul_of_nonneg_left ((m i).trace (ho i)) (hw i)
  simpa only [mul_one_div,mul_add,mul_assoc,mul_left_comm,mul_comm] using e

#print axioms trace_bound
#print axioms Mode.trace
#print axioms trace_condition
end ADM.Quantum.NormalField
