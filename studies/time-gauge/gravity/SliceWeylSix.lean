import SliceWeylEscape
import SliceWeylLift
import SliceWeylReserve

/-! # The six-graviton reference simulates the full free dynamics on each compact interval. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

def sixPlan : Lift.Scheme := ⟨Reserve.encode,fun _ => 6,fun R => 6*(R:ℝ)⟩

theorem six : Lift.Reserve sixPlan where
  inj := Reserve.encode_injective
  zero := Reserve.encode_hasZero
  charge := Reserve.encode_charge
  count := Reserve.encode_card
  limit μ := by
    have h := (Reserve.cost_limit μ).add_const (total μ)
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp [sixPlan]
    ring

theorem six_neutral (R : ℕ) (x : Space) : toAmbient (six.seat R x) ∈ neutral :=
  six.seat_neutral R x

theorem six_simulates (x : Space) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖flow t (six.seat R x) - Escape.tone (6*(R:ℝ)) t • six.seat R (flow t x)‖ < ε := by
  filter_upwards [six.uniform_encoded x T he] with R hr t ht
  have h := hr t ht
  let a := 6 * (R:ℝ) * t
  have heq : phase a * Escape.tone (6*(R:ℝ)) t = 1 := by
    change phase a * phase (-a) = 1
    rw [← phase_add,add_neg_cancel]
    simp [WaveSharp.phase]
  have hn (u : Space) : ‖phase a • u‖ = ‖u‖ := by rw [norm_smul,phase_norm,one_mul]
  rw [← hn,smul_sub,smul_smul,heq,one_smul]
  exact h

theorem six_clock (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, Escape.Clock T 1 ε (six.seat R (embed ground))
      (six.seat R Escape.tick) := by
  filter_upwards [six_simulates (embed ground) T he, six_simulates Escape.tick T he]
    with R hg hu
  refine Escape.clock_of_simulation (six.seat R) (six_neutral R)
    (Escape.tone (6*(R:ℝ))) ?_
  intro t ht x hx
  have ht' : |t| ≤ T := (abs_of_nonneg ht.1).trans_le ht.2
  rcases hx with rfl | hx
  · exact (hg t ht').le
  · rw [Set.mem_singleton_iff] at hx
    subst x
    exact (hu t ht').le

theorem six_separation {T : ℝ} (ht : 0 < T) :
    (∀ ε : ℝ, 0 < ε → ∃ v w : Space, Escape.Clock T 1 ε v w) ∧
    ¬ ∃ v w : Space, Escape.Clock T 1 0 v w := by
  constructor
  · intro ε he
    obtain ⟨R,hR⟩ := (six_clock T he).exists
    exact ⟨_,_,hR⟩
  · rintro ⟨v,w,h⟩
    exact Escape.no_exact ht Escape.unit_forbidden h

#print axioms six
#print axioms six_neutral
#print axioms six_simulates
#print axioms six_clock
#print axioms six_separation

end Tidal.Fock

end ADM.Slice
