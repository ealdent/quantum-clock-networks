import SliceWeylSix
import SliceWeylLocal

/-! # Two Weyl probes on the neutral domain with the physical free flow. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}
open Quantum.HJ.Flow
open DeSitter (eta)
open Fock (Core embed six)
open Quantum.AntiWick.Infinite (neutral)
namespace Carrier

variable {K : Set (ℝ × ℝ)} {h b : ℝ}

def probe (p : Profile δ) (c : ℝ) (u : Slot) (x : X)
    (s : ℝ × ℝ → ℝ) (hs : Continuous s) : Fock.Lift.Reading (ℝ × ℝ) where
  a := packet p u 0 x
  ha := packet_sum p u 0 x
  h0 := packet_zero p u 0 x
  time z := eta c (s z)
  continuous := (show Continuous (eta c) from
    continuous_iff_continuousAt.mpr fun a => (DeSitter.eta_deriv c a).continuousAt).comp hs

theorem standard (p : Profile δ) (c : ℝ) (u : Slot) (x : X)
    (s : ℝ × ℝ → ℝ) (hs : Continuous s) (z : ℝ × ℝ) :
    (probe p c u x s hs).standard z = read p u (eta c (s z)) x := by
  have ha : (probe p c u x s hs).packet z = packet p u (eta c (s z)) x := by
    simpa only [neg_zero,zero_add,add_zero] using packet_shift p u 0 (eta c (s z)) x 0
  unfold Fock.Lift.Reading.standard read
  congr 1

def bracket (R : ℕ) (p : Profile δ) (q : Profile ε) (c : ℝ)
    (u v : Slot) (x y : X) (a : Core) (z : ℝ × ℝ) : ↥neutral :=
  let P := probe p c u x Prod.fst continuous_fst
  let Q := probe q c v y Prod.snd continuous_snd
  let w := six.identify R a
  (six.query R P z (six.query R Q z w)).val - (six.query R Q z (six.query R P z w)).val

def response (p : Profile δ) (q : Profile ε) (c : ℝ) (u v : Slot)
    (x y : X) (z : ℝ × ℝ) : ℂ :=
  ∑' k, kernel (p.combine q) u v (eta c z.2 - eta c z.1) (x-y) k

theorem uniform (p : Profile δ) (q : Profile ε) (c : ℝ) (u v : Slot)
    (x y : X) (a : Core) (hK : IsCompact K) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ z ∈ K,
      ‖bracket R p q c u v x y a z -
       response p q c u v x y z • (six.identify R a).val‖ < b := by
  refine six.commutator_limit (probe p c u x Prod.fst continuous_fst)
    (probe q c v y Prod.snd continuous_snd) a hK (response p q c u v x y) ?_ hb
  intro z _
  rw [standard,standard]
  exact DFunLike.congr_fun (read_ccr p q u v (eta c z.1) (eta c z.2) x y) a

#print axioms standard
#print axioms uniform

end Carrier
end Tidal

end ADM.Slice
