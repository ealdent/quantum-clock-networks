import SplitRayLimit
import SplitSqueezeBestWindow

/-! # Stationary transition probabilities for a squeezed vacuum under scalar subtractions -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace ComplexConjugate
open LocalPulse

open Oscillation MeasureTheory SplitWick.Recovery
variable {J : ℕ → ℕ} {d r e : ℕ → ℝ}

def drive (j : ℕ) (d r e : ℝ) : Slice.Pair.Op Finite.Space :=
  (e:ℂ) • (1 : Slice.Pair.Op Finite.Space) - physical j d r

theorem drive_self (j : ℕ) (d r e : ℝ) : IsSelfAdjoint (drive j d r e) := by
  apply IsSelfAdjoint.sub
  · exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (by exact star_one _)
  · exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (capped_self _ _ _)

def orbit (J : ℕ → ℕ) (d r e : ℕ → ℝ) (i : ℕ) (t : ℝ) : Finite.Space :=
  Slice.kick t (drive (J i) (d i) (r i) (e i)) ground

theorem orbit_zero (i : ℕ) : orbit J d r e i 0 = ground := by
  rw [orbit, Slice.GroupLaw.kick_zero, ContinuousLinearMap.one_apply]

theorem orbit_unit (i : ℕ) (t : ℝ) : ‖orbit J d r e i t‖ = 1 :=
  (Slice.kick_norm t (drive_self _ _ _ _) _).trans ground_unit

theorem orbit_continuous (i : ℕ) : Continuous (orbit J d r e i) := by
  simpa only [evolve, neg_neg] using
    (evolve_continuous (-(drive (J i) (d i) (r i) (e i))) ground)

theorem orbit_stationary (i : ℕ) (t s : ℝ) :
    loss (orbit J d r e i s) (orbit J d r e i t) =
      loss (orbit J d r e i 0) (orbit J d r e i (t - s)) := by
  rw [orbit_zero]
  unfold orbit loss
  conv_lhs =>
    rw [show t = s + (t - s) by ring, Slice.GroupLaw.kick_add, ContinuousLinearMap.mul_apply,
      Slice.kick_inner _ (drive_self _ _ _ _)]

theorem orbit_loss (i : ℕ) (t : ℝ) :
    loss (orbit J d r e i 0) (orbit J d r e i t) =
      1 - survival (J i) (d i) (r i) (e i) t := by
  rw [orbit_zero]
  rfl

#print axioms drive_self
#print axioms orbit_zero
#print axioms orbit_unit
#print axioms orbit_continuous
#print axioms orbit_stationary
#print axioms orbit_loss

end ADM.Split.Squeeze.Band
