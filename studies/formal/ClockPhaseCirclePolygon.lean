import Formal.ClockPhaseCircleRegular

/-!
Sum the half-chord lengths on a regular polygon by telescoping the differences of adjacent cosines.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def half (m : ℕ) : ℝ := π/(2*m)
def constant (m : ℕ) : ℝ := cot (half m)/m

theorem angle (p : 0 < m) : 0 < half m ∧ half m ≤ π/2 := by
  have g : (1:ℝ) ≤ m := by exact_mod_cast p
  exact ⟨by unfold half;positivity,div_le_div_of_nonneg_left pi_pos.le
    (by norm_num) (by linarith only [g])⟩

theorem sine (p : 0 < m) : 0 < sin (half m) :=
  sin_pos_of_pos_of_lt_pi (angle p).1 ((angle p).2.trans_lt (by linarith only [pi_pos]))

theorem pair (p : 0 < m) (i : Fin m) :
    2*sin (half m)*|sin (phase i)| =
    cos ((i.val:ℝ)*π/m-half m) - cos ((((i.val:ℝ)+1)*π/m)-half m) := by
  have h := short i
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 h.2.le)]
  have e : ((i.val:ℝ)+1)*π/m-half m = phase i+half m := by
    unfold phase half
    field_simp
    ring
  rw [e,← show phase i = (i.val:ℝ)*π/m from rfl,cos_sub,cos_add]
  ring

theorem chords (p : 0 < m) :
    ∑ i : Fin m, |sin (phase i)| = cot (half m) := by
  rw [cot_eq_cos_div_sin,eq_div_iff (sine p).ne']
  have u : (m:ℝ)*π/m = π := by field_simp
  let f (j : ℕ) := cos ((j:ℝ)*π/m-half m)
  have r : 2*sin (half m) * ∑ i : Fin m, |sin (phase i)| = 2*cos (half m) := by
    calc
      _ = ∑ i : Fin m, (f i.val - f (i.val+1)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by simpa only [f,Nat.cast_add,Nat.cast_one] using pair p i
      _ = f 0-f m := by
        rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)),sum_range_sub']
      _ = _ := by simp only [f,u,cos_pi_sub,Nat.cast_zero,zero_mul,zero_div,zero_sub,cos_neg];ring
  linarith only [r]

theorem polygon (p : 0 < m) (z : ℝ) :
    score (flat m z) phase = z * constant m := by
  simp only [score,flat,← mul_sum,chords p,constant]
  ring

theorem maximum (p : 0 < m) (g : Admissible m w a) :
    score w a ≤ (∑ i, w i) * constant m := by
  rw [← polygon p]
  exact bound p g (regular m (sum_nonneg fun i _ => g.weights i)) (total p _).symm

end ClockNetwork.PhaseCircle
