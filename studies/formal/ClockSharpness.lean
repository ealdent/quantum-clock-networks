import Formal.ClockSideChannel

/-!
The same preparation cost supports two incompatible limiting values of
the order test. The two states have identical snapshot distributions
at each size and the ground state's visible statistics in the limit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

open Filter Topology
open scoped Real

theorem error_limit : Tendsto errorSize atTop (𝓝 0) := by
  have d := (wide.const_div_atTop 1).add ((tall.const_div_atTop 1).pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at d
  exact d

variable {N Q : ℕ → ℕ} (growth : Tendsto N atTop atTop)
include growth
theorem vanishing {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ k, (f k)^2 ≤ c * errorSize (N k)) : Tendsto f atTop (𝓝 0) := by
  have a := (error_limit.comp growth).const_mul c
  rw [mul_zero] at a
  have b : Tendsto (fun k => (f k)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a (fun _ => sq_nonneg _) h
  have d := b.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at d
  exact (tendsto_zero_iff_abs_tendsto_zero f).mpr d

variable [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)] [∀ k, NeZero (Q k)]
variable (e : ∀ k, (N k : ZMod (Q k)) ≠ 0) (S : ∀ k, Split (N k))
include e

theorem side_limit {Y : ℕ → Type} [∀ k, Fintype (Y k)]
    (M : ∀ k, Wall.Paint (N k) (Q k) → Wall.Probe (Rows (N k)) (Y k)) :
    Tendsto (fun k => (∑ b, (readout (M k)).event (choice (S k) b)) -
      (readout (M k)).event (ideal (N k) (Q k))) atTop (𝓝 0) := by
  apply vanishing growth (c:=1)
  intro k
  rw [one_mul]
  exact colored (e k) (S k) (M k)

theorem trial_limit :
    Tendsto (fun k => reading (S k) (trial (N k) (Q k))) atTop (𝓝 (2*√2)) := by
  have d := vanishing growth (f:=fun k => reading (S k) (trial (N k) (Q k)) - signal (N k))
    (fun k => Layer.before (e k) (S k))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using d.add (score_limit.comp growth)

theorem sharp :
    Tendsto (fun k => orderScale (N k) *
      (∑ b, Wall.energy (fixed (graph (N k))) (choice (q:=Q k) (S k) b))) atTop (𝓝 4) ∧
    Tendsto (fun k => orderScale (N k) *
      Wall.energy (fixed (graph (N k))) (trial (N k) (Q k))) atTop (𝓝 4) ∧
    Tendsto (fun k => reading (S k) (trial (N k) (Q k))) atTop (𝓝 (2*√2)) ∧
    (∀ k, (∑ b, reading (S k) (choice (q:=Q k) (S k) b)) = √2) := by
  refine ⟨(upper_limit.comp growth).congr' ?_,(upper_limit.comp growth).congr' ?_,
    trial_limit growth e S,fun k => (experiment (e k) (S k)).2.2.1⟩
  · exact Eventually.of_forall fun k => congrArg (orderScale (N k) * ·)
      (experiment (e k) (S k)).2.1.symm
  exact Eventually.of_forall fun k => congrArg (orderScale (N k) * ·) (trial_unit (e k)).2.symm

end ClockNetwork.Layer
