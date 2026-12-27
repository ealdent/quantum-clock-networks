import Formal.ClockOffsetFidelity

/-!
The tradeoff between the sampling interval and a
required energy margin is both necessary and attainable.
All statements concern this specific clock architecture.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Filter Topology Real

variable (q : Profile) {a μ δ : ℝ}
theorem fastest (d : ℕ) (hd : 2 ≤ d) (u : 0 < δ)
    (m : μ ≤ surplus q d δ a) :
    2*π / (a*q.level-μ+δ) ≤ interval δ d := by
  rw [surplus,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one] at m
  have t : (d:ℝ)*δ ≤ a*q.level-μ+δ := by linarith
  have pos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos pos u) t

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
variable (growth : Tendsto N atTop atTop) (b : μ < a*q.level)
include growth b

theorem interval_floor (D : ℕ → ℕ)
    (h : ∀ᶠ k in atTop, 2 ≤ D k ∧ μ ≤ surplus q (D k) (spacing (N k)) a)
    {x : ℝ} (w : Tendsto (fun k => interval (spacing (N k)) (D k)) atTop (𝓝 x)) :
    2*π/(a*q.level-μ) ≤ x := by
  have l := (tendsto_const_nhds (x:=2*π)).div
    ((tendsto_const_nhds (x:=a*q.level-μ)).add (spacing_zero growth))
    (by rw [add_zero];exact (sub_pos.mpr b).ne')
  rw [add_zero] at l
  exact le_of_tendsto_of_tendsto l w
    (h.mono fun k e => fastest q _ e.1 spacing_pos e.2)

theorem optimal_rate :
    let D := fun k => ticks (a*q.level-μ) (spacing (N k))
    (∀ᶠ k in atTop, 2 ≤ D k ∧ μ < surplus q (D k) (spacing (N k)) a) ∧
    Tendsto (fun k => surplus q (D k) (spacing (N k)) a) atTop (𝓝 μ) ∧
    Tendsto (fun k => interval (spacing (N k)) (D k)) atTop (𝓝 (2*π/(a*q.level-μ))) ∧
    Tendsto (fun k => (D k:ℝ)/(N k:ℝ)^4) atTop (𝓝 ((a*q.level-μ)/(8*π^2))) := by
  have y := sub_pos.mpr b
  have r := surplus_limit growth _ y q a
  rw [sub_sub_cancel] at r
  refine ⟨?_,r,resolution_limit growth _ y,tick_count_limit growth _ y⟩
  filter_upwards [(more_ticks growth _ y).eventually (eventually_ge_atTop 2)] with k g
  have z := (reserve _ (spacing (N k)) y spacing_pos q a).1
  rw [sub_sub_cancel] at z
  exact ⟨g,z⟩

end ClockNetwork.Offset
