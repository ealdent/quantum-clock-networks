import NormalVirial
import Mathlib.Tactic.Linarith

/-! # The force needed by a regular scalar grows at least as its inverse cubed width -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem force_bound {q p f h z : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (hz : 0 ≤ z) (u : 1 ≤ 2*q*p)
    (v : p^2 ≤ q*f + h + 2*p*z) :
    1 ≤ 4 * (q^3 * f + q^2 * h + q * z) := by
  have hp' : 0 < p := lt_of_le_of_ne hp (by intro he; rw [← he] at u; linarith)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp')
  rw [mul_one]
  refine v.trans ?_
  calc
    _ ≤ (2*q*p)^2 * (q*f+h) + (2*q*p) * (2*p*z) :=
      add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ u))
        (le_mul_of_one_le_left (by positivity) u)
    _ = _ := by ring

variable {J : D →ₗ[ℂ] E} {H Q P : Module.End ℂ D} {x : D} {F : E}

theorem Mode.force_width (m : Mode J H Q P x F) :
    1 ≤ 4 * (‖J (Q x)‖^3 * ‖F‖ + ‖J (Q x)‖^2 * ‖J (H x)‖ +
       ‖J (Q x)‖ * ‖J (Q (H x))‖) :=
  force_bound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) m.uncertainty m.estimate

variable {α : Type*} {l : Filter α} [l.NeBot]
  {A B : α → Module.End ℂ D} {R : α → E}

omit [l.NeBot] in
theorem force_floor (m : ∀ i, Mode J H (A i) (B i) x (R i))
    (hq : Tendsto (fun i => ‖J (A i x)‖) l (𝓝 0))
    (hz : Tendsto (fun i => ‖J (A i x)‖ * ‖J (A i (H x))‖) l (𝓝 0))
    {c : ℝ} (hc : c < 1/4) :
    ∀ᶠ i in l, c < ‖J (A i x)‖^3 * ‖R i‖ := by
  have t : Tendsto (fun i => ‖J (A i x)‖^2 * ‖J (H x)‖ +
      ‖J (A i x)‖ * ‖J (A i (H x))‖) l (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] using
      (((hq.pow 2).mul_const ‖J (H x)‖).add hz)
  filter_upwards [t.eventually (gt_mem_nhds (show 0 < 1/4 - c by linarith))] with i hi
  exact by linarith only [hi,(m i).force_width]

theorem incompatible (m : ∀ i, Mode J H (A i) (B i) x (R i))
    (hq : Tendsto (fun i => ‖J (A i x)‖) l (𝓝 0))
    (hz : Tendsto (fun i => ‖J (A i x)‖ * ‖J (A i (H x))‖) l (𝓝 0))
    (hf : Tendsto (fun i => ‖J (A i x)‖^3 * ‖R i‖) l (𝓝 0)) : False := by
  obtain ⟨i,hi,hi'⟩ := ((force_floor m hq hz (show (1:ℝ)/8 < 1/4 by norm_num)).and
    (hf.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))).exists
  exact (lt_asymm hi hi')

#print axioms force_bound
#print axioms Mode.force_width
#print axioms force_floor
#print axioms incompatible
end ADM.Quantum.NormalField
