import Formal.ClockOffsetReserve

/-!
At fixed strength, more sites allow more clock labels,
but the best time interval approaches a positive constant.
Keeping a nonzero preparation margin uses fewer labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Filter Topology Real

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
variable (growth : Tendsto N atTop atTop)
variable (b : ℝ) (hb : 0 < b)
include growth hb

theorem bandwidth_limit : Tendsto
    (fun k => (ticks b (spacing (N k)):ℝ)*spacing (N k)) atTop (𝓝 b) := by
  have h := (tendsto_const_nhds (x:=b)).add (spacing_zero growth)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => enough_ticks _ _ spacing_pos) (fun _ => (round_ticks _ _ hb spacing_pos).le)

theorem tick_count_limit : Tendsto
    (fun k => (ticks b (spacing (N k)):ℝ)/(N k:ℝ)^4) atTop (𝓝 (b/(8*π^2))) := by
  have h := (bandwidth_limit growth b hb).div (spacing_limit growth) (by positivity)
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact mul_div_mul_right _ _ (spacing_pos (n:=N k)).ne'

theorem resolution_limit : Tendsto
    (fun k => interval (spacing (N k)) (ticks b (spacing (N k)))) atTop (𝓝 (2*π/b)) :=
  tendsto_const_nhds.div (bandwidth_limit growth b hb) hb.ne'

theorem surplus_limit (q : Profile) (a : ℝ) : Tendsto
    (fun k => surplus q (ticks b (spacing (N k))) (spacing (N k)) a) atTop
      (𝓝 (a*q.level-b)) := by
  have h := (tendsto_const_nhds (x:=a*q.level-b)).add (spacing_zero growth)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => (reserve _ _ hb spacing_pos q a).1.le)
    (fun _ => (reserve _ _ hb spacing_pos q a).2)

theorem more_ticks : Tendsto (fun k => ticks b (spacing (N k))) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  have h := (tendsto_const_nhds (x:=(m:ℝ))).mul (spacing_zero growth)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hb)] with k hk
  exact le_of_lt (Nat.lt_ceil.mpr ((lt_div_iff₀ spacing_pos).mpr hk))

end ClockNetwork.Offset
