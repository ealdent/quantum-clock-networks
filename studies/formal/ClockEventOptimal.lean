import Formal.ClockEventBound

/-!
The exact largest change in an event probability
under a replacement of the first sharp input. The
attaining test has no sensitivity to the second dial.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (r : Y → ℂ) (h : weight r = 1) (ε : ℝ) (b : 0 ≤ ε) (m : usable L T ε)
variable (x z y : ZMod d) (k : x ≠ z) (u : ℝ)

def tilted (i : ZMod d) := (1 + u * swing x z i)/2
include k in
theorem tilted_cost : square (tilted x z u) (1/2) = u^2 / (2*d) := by
  have a (i : ZMod d) : (tilted x z u i-1/2)^2 = u^2/4*(swing x z i)^2 := by
    unfold tilted
    ring
  rw [square]
  simp_rw [a,← mul_sum,swing_sq _ _ k]
  ring

omit [NeZero d] in
theorem tilted_valid (p : 0 ≤ u) (w : u ≤ 1) (i : ZMod d) :
    tilted x z u i ∈ Set.Icc (0:ℝ) 1 := by
  have a := mul_le_mul_of_nonneg_left (swing_range x z i) p
  rw [← abs_of_nonneg p,← abs_mul,mul_one,abs_of_nonneg p,abs_le] at a
  unfold tilted
  exact ⟨by linarith [a.1],by linarith [a.2]⟩

include b in
theorem ceiling_nn : 0 ≤ ceiling L ε := by unfold ceiling;positivity

theorem ceiling_le : ceiling L ε ≤ 1 := min_le_left _ _

include b in
theorem budget : L.a^2 * (ceiling L ε ^ 2 / (2*d)) ≤ ε^2 := by
  have p : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have f := (le_div_iff₀ (abs_pos.mpr L.active)).mp
    (show ceiling L ε ≤ Real.sqrt (2*d)*ε/|L.a| from min_le_right _ _)
  have v := pow_le_pow_left₀ (mul_nonneg (ceiling_nn L ε b) (abs_nonneg _)) f 2
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at v
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linear_combination v

include d2 b h k in
theorem binary : IsGreatest {z' | ∃ S, usable L S ε ∧ contrast L S r (x,y) (z,y) = z'}
    (ceiling L ε) := by
  let a := tilted x z (ceiling L ε)
  let S := dialTest (fun q => a q.1) X Y
  have p := ceiling_nn L ε b
  refine ⟨⟨S,single L a (1/2) (tilted_valid x z _ p (ceiling_le _ _)) ?_,?_⟩,?_⟩
  · rw [show square a (1/2) = _ from tilted_cost x z k _]
    exact budget L ε b
  · rw [contrast,test_reads L r _ h,test_reads L r _ h]
    simp only [a,tilted,(swing_extremes _ _ k).1,(swing_extremes _ _ k).2]
    convert abs_of_nonneg p using 2
    ring
  rintro _ ⟨T,m,rfl⟩
  exact ceiling_bound d2 L T r h ε b m x z y k

end ClockNetwork.Event
