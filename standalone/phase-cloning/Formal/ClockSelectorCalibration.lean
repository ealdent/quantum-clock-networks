import Formal.ClockSelectorFidelity
import Formal.ClockSelectorScale

/-!
The ring Hamiltonian gives both competing scales without
truncating its higher levels. Calibrating the coupling against
the spacing lets both the ring size and the tick count grow.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]
set_option synthInstance.maxSize 256

open Filter Topology Real

theorem physical_gap (e : (n:ZMod q) ≠ 0) {m : ℕ} (hm : 0 < m)
    {a : ℝ} (h : spacing n ≤ a) :
    IsLeast (quotients (standing e) a m) (margin m (spacing n) a) ∧
    Invariant (combined (standing e) a m) (check (standing e) m) :=
  ⟨gap _ a ring_sym (floor e) hm spacing_pos.le h,invariant _ _ ring_sym m⟩

theorem scaled_margin {δ : ℝ} (d : 0 ≤ δ) (c : ℝ) (m : ℕ) :
    margin m δ (c*δ) = δ * margin m 1 c := by
  rw [margin,margin,mul_min_of_nonneg _ _ d]
  congr 1 <;> ring

theorem double_limit {N M : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
    (growth : Tendsto N atTop atTop) (ticks : Tendsto M atTop atTop)
    {c : ℝ} (h : 1 < c) :
    Tendsto (fun k => (N k:ℝ)^4 * ((M k:ℝ)+1)^2 *
      margin (M k) (spacing (N k)) (c * spacing (N k))) atTop (𝓝 (8*c*π^4)) := by
  have r := (spacing_limit growth).mul ((gap_scale h).comp ticks)
  rw [show 8*π^2*(c*π^2) = 8*c*π^4 by ring] at r
  refine r.congr (fun k => ?_)
  simp only [Function.comp_apply,scaled_margin spacing_pos.le]
  ring

local instance : Fact (2 < (6:ℕ)) := ⟨by decide⟩

theorem six_gap {a : ℝ} (h : spacing 6 ≤ a) :
    IsLeast (quotients sixBanks a 5) (min (a-spacing 6) (a*(2-√3))) := by
  rw [← five]
  exact gap _ _ ring_sym (floor (by decide)) (by decide) spacing_pos.le h

theorem twice_spacing :
    IsLeast (quotients sixBanks (2 * spacing 6) 5) ((4-2*√3)*spacing 6) := by
  have e : 0 < spacing 6 := spacing_pos
  have p : (3:ℝ)/2 ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have k := six_gap (a:=2*spacing 6) (by linarith)
  rw [min_eq_right (by nlinarith [mul_le_mul_of_nonneg_right p e.le]),
    show 2*spacing 6*(2-√3) = (4-2*√3)*spacing 6 by ring] at k
  exact k

end ClockNetwork.Selection
