import Formal.ClockDualToneFour

/-!
The chosen four settings can recover every exactly
distinguishable sign. At rational ratios a fixed fraction
of the full-curve separation also suffices under noise.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}

theorem positive (g : x ∈ Set.Icc (0:ℝ) (π/2)) (l : 0 < x) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi l (g.2.trans_lt (half_lt_self pi_pos))

theorem Good.robust (l : Good r β ε) : Robust r β ε := by
  obtain ⟨D,w⟩ := l
  exact ⟨fun z => D (ClockTrials.read (ask r) z),fun t f _ _ g =>
    w t f _ fun i => g (ask r i).1 (ask r i).2⟩

theorem exact_four (d : 0 < r) : Good r β 0 ↔ Robust r β 0 := by
  refine ⟨Good.robust,fun a => decode d (fun x => ?_)⟩
  have g := (robust_iff d).mp a x
  rw [mul_zero] at g
  simpa using sq_pos_of_pos g

theorem Minimum.four (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ) :
    Good r β (sin δ / 3) := by
  refine decode d (fun x => ?_)
  have e : 0 < sin δ := positive a.range m
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ e.le (increasing a.range (miss_range ..) (a.1 x)) 2)
  nlinarith [sq_pos_of_pos e]

theorem Minimum.zero (a : Minimum r β δ) (z : δ = 0) :
    ¬ Better (oriented (pair r β)) Prod.snd := by
  obtain ⟨x,l⟩ := a.2
  exact no_advantage fun _ e => ⟨x,by rwa [l,z,sin_zero]⟩

theorem elusive (d : 0 < r) (h : Incommensurate r) :
    Good r (π/2) 0 ∧ ¬ Better (oriented (pair r (π/2))) Prod.snd :=
  ⟨(exact_four d).mpr (irrational d h).1,(irrational d h).2.2 _⟩

end ClockNetwork.DualTone
