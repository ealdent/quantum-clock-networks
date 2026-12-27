import Formal.ClockBandFilterStep

/-!
Every ratio between two allowed modes is a point on
a short arc. Its real part belongs to a list of r
cosines, including the value one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


def arc (d r : ℕ) := (r:ℝ) * BandClock.tick d
def key (d : ℕ) (k : Fin r) := cos (arc d k.val)
def ratio (d : ℕ) (m l : Fin r) := root d ^ m.val * conj (root d ^ l.val)

theorem angle (p : 0 < r) (h : 4*r ≤ d) : arc d r ∈ Set.Icc (0:ℝ) (π/2) := by
  have a : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have b : (4:ℝ)*r ≤ d := by exact_mod_cast h
  rw [arc,BandClock.tick,← mul_div_assoc]
  exact ⟨by positivity,(div_le_iff₀ a).mpr (by nlinarith [mul_le_mul_of_nonneg_left b pi_pos.le])⟩

theorem floor_nn (p : 0 < r) (h : 4*r ≤ d) : 0 ≤ cos (arc d r) :=
  cos_nonneg_of_mem_Icc ⟨(by linarith [pi_pos] : -(π/2) ≤ 0).trans (angle p h).1,(angle p h).2⟩

theorem floor_le (h : 4*r ≤ d) (k : Fin r) : cos (arc d r) ≤ key d k := by
  have a := angle (Nat.zero_lt_of_lt k.isLt) h
  have b : 0 ≤ BandClock.tick d := by unfold BandClock.tick;positivity
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) b)
    (a.2.trans (by linarith [pi_pos])) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr k.isLt.le) b)

theorem key_nn (h : 4*r ≤ d) (k : Fin r) : 0 ≤ key d k :=
  (floor_nn (Nat.zero_lt_of_lt k.isLt) h).trans (floor_le h k)

theorem unit (d : ℕ) (m l : Fin r) : ‖ratio d m l‖ = 1 := by
  rw [ratio,norm_mul,Complex.norm_conj,norm_pow,norm_pow,root_unit,one_pow,one_pow,one_mul]

theorem index (d : ℕ) (m l : Fin r) : ∃ k : Fin r, (ratio d m l).re = key d k := by
  rw [ratio,root,ToneRead.power,ToneRead.power,ToneRead.conj_spin,← ToneRead.add,
    (ToneRead.components _).1]
  rcases le_total l.val m.val with b|b
  · refine ⟨⟨m.val-l.val,by omega⟩,?_⟩
    change _ = cos (((m.val-l.val:ℕ):ℝ) * BandClock.tick d)
    rw [Nat.cast_sub b,sub_mul,sub_eq_add_neg]
  refine ⟨⟨l.val-m.val,by omega⟩,?_⟩
  change _ = cos (((l.val-m.val:ℕ):ℝ) * BandClock.tick d)
  rw [Nat.cast_sub b,← cos_neg ((l.val - (m.val:ℝ)) * BandClock.tick d)]
  congr 1;ring

end ClockNetwork.BandFilter
