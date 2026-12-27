import Formal.ClockLocalMeter

/-!
The small detector is insensitive to winding direction. It gives
every answer with the same marginal probability and recovers a
positive fraction of the phase amplitude.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout
def fractionSeen (n : ℕ) [NeZero n] [Fact (2 < n)] :=
  spacing n * amplitude n / (n * rangeCost n)

theorem seen_pos : 0 < fractionSeen n :=
  div_pos (mul_pos spacing_pos amplitude_pos)
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) cost_pos)

variable (t : ZMod n) (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

theorem local_rest :
    (nearbyMeter n q).effect t (rest n q) (rest n q) = 1/(n:ℂ) := by
  change localForm t _ _ = _
  simp only [localForm,detector,(rest_probe e).1,(rest_probe e).2,dot_self,(stationary e).2,
    Complex.ofReal_one,mul_zero,add_zero,zero_div]

theorem local_motion :
    (nearbyMeter n q).effect t (travel b n q) (travel b n q) = 1/(n:ℂ) := by
  change localForm t _ _ = _
  simp only [localForm,detector,(motion_probe b e).1,(motion_probe b e).2,dot_self,
    (traveling b e).2,Complex.ofReal_one,mul_zero,add_zero,zero_div]

theorem local_pair :
    (nearbyMeter n q).effect t (rest n q) (travel b n q) =
      (fractionSeen n:ℂ) * phase false t / n := by
  change localForm t _ _ = _
  rw [localForm,detector,(cross_probe b e).1,(cross_probe b e).2,orthogonal b e,zero_add,
    fractionSeen,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  linear_combination (↑(spacing n):ℂ) * (↑(amplitude n):ℂ) /
    ((n:ℂ)^2*rangeCost n) * Complex.re_add_im (phase false t)

omit e [NeZero q] [Fact (2 < n)] in
theorem pair_split (j : ZMod n) (c : ℝ) :
    (c * phase false t) * conj (c * phase false j) +
      conj (c * phase false t) * (c * phase false j) =
      2 * (↑(c^2):ℂ) * (phase false (t-j)).re := by
  have d := Complex.add_conj (phase false (t-j))
  rw [phase_sub,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at d
  rw [map_mul,map_mul,Complex.conj_ofReal,Complex.ofReal_pow,phase_sub]
  linear_combination (c:ℂ)^2*d

def nearState (b : Bool) (q : ℕ) (t : ZMod n) :=
  state (rest n q) (travel b n q) (fractionSeen n * phase false t)
def nearLaw (t j : ZMod n) := (1+fractionSeen n^2*(phase false (t-j)).re)/n

theorem local_post (y z : Basis n q) :
    (n:ℂ)*(nearbyMeter n q).post t (joint b n q) y z = nearState b q t y z := by
  rw [joint,Meter.shared,← Meter.adjoint _ _ (rest n q) (travel b n q),local_motion t b e,
    local_rest t e,local_pair t b e,map_div₀,map_natCast,nearState,state]
  have d : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem local_predict (j : ZMod n) :
    (nearbyMeter n q).outcome j (nearState b q t) = (nearLaw t j:ℂ) := by
  rw [nearState,Meter.qubit,← Meter.adjoint _ _ (rest n q) (travel b n q),local_motion j b e,
    local_rest j e,local_pair j b e,map_div₀,map_natCast,nearLaw,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_natCast]
  linear_combination pair_split t j (fractionSeen n) / (2*(n:ℂ))

end ClockNetwork.Resonance
