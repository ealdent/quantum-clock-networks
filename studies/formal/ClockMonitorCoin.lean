import Formal.ClockMonitorEquivalent

/-!
Mix an honest reading with a uniform guess. When the
flag is accessible, guess uniformly before completion.
Every event then has an explicit probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (see : Bool) (t : ℝ) (u : 0 ≤ t) (v : t ≤ 1)
def portion (c : Bool) := if see = true ∧ c = false then 0 else t
def coin (i : ZMod d) (c : Bool) (j : ZMod d) :=
  portion see t c * Event.point j i + (1-portion see t c)/(d:ℝ)

include u v in
theorem portion_iv (c : Bool) : portion see t c ∈ Set.Icc (0:ℝ) 1 := by
  rw [portion]
  split
  · simp
  exact ⟨u,v⟩

omit [NeZero d] in
theorem coin_event (S : Finset (ZMod d)) (c : Bool) (j : ZMod d) :
    mix (coin see t) S c j = portion see t c * Event.tick S j +
      (1-portion see t c)*Event.fraction d S.card := by
  simp only [mix,coin,sum_add_distrib,← mul_sum,Event.point,sum_ite_eq',sum_const,
    nsmul_eq_mul,Event.tick,Event.fraction]
  ring

theorem coin_normal (c : Bool) (j : ZMod d) : ∑ i, coin see t i c j = 1 := by
  change mix _ univ _ _ = _
  rw [coin_event]
  simp [Event.tick,Event.fraction,ZMod.card]

include u v in
theorem valid_coin (i : ZMod d) (c : Bool) (j : ZMod d) :
    coin see t i c j ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨m,n⟩ := portion_iv see t u v c
  have w := Event.valid_rule _ m n {i} (j,0)
  simpa [coin,Event.blend,Event.answers,Event.tick,Event.point,Event.fraction,Event.lag,
    eq_comm] using w

omit [NeZero d] in
theorem legal_coin : see = true ∨ ∀ i : ZMod d, coin see t i true = coin see t i false := by
  cases see <;> simp [funext_iff,coin,portion]

end ClockNetwork.Monitor
