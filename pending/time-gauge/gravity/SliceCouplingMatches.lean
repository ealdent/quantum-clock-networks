import SlicePairBase

/-! # Coupling equations are stable under taking the conormal square -/
noncomputable section
namespace ADM.Slice.Coupling
open Module Symbol
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000
section Algebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  {A B S T : R} {m : ℝ}

/-- Equality of the two changes at the probe, weighted by a real lapse value. -/
def Matches (A B : R) (m : ℝ) (T : R) : Prop :=
  B * T - T * B = m • (A * T - T * A)

namespace Matches

theorem iff_commute : Matches A B m T ↔ Commute (B - m • A) T := by
  change B * T - T * B = m • (A * T - T * A) ↔ (B - m • A) * T = T * (B - m • A)
  rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_sub]
  constructor
  · intro h
    calc
      _ = B * T - T * B - m • (A * T) + T * B := by abel
      _ = _ := by rw [h]; abel
  · intro h
    calc
      _ = B * T - m • (A * T) - T * B + m • (A * T) := by abel
      _ = _ := by rw [h]; abel

theorem commute (h : Matches A B m T) (ha : Commute A T) : Commute B T := by
  unfold Matches at h
  rw [ha.eq,sub_self,smul_zero] at h
  exact sub_eq_zero.mp h

theorem add (h : Matches A B m S) (k : Matches A B m T) : Matches A B m (S+T) :=
  iff_commute.mpr ((iff_commute.mp h).add_right (iff_commute.mp k))

theorem sub (h : Matches A B m S) (k : Matches A B m T) : Matches A B m (S-T) :=
  iff_commute.mpr ((iff_commute.mp h).sub_right (iff_commute.mp k))

theorem neg (h : Matches A B m T) : Matches A B m (-T) :=
  iff_commute.mpr (iff_commute.mp h).neg_right

theorem smul (h : Matches A B m T) (c : ℝ) : Matches A B m (c • T) :=
  iff_commute.mpr ((iff_commute.mp h).smul_right c)

theorem mul (h : Matches A B m S) (k : Matches A B m T) : Matches A B m (S*T) :=
  iff_commute.mpr ((iff_commute.mp h).mul_right (iff_commute.mp k))

theorem sq (h : Matches A B m T) : Matches A B m (T^2) :=
  iff_commute.mpr ((iff_commute.mp h).pow_right 2)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Matches A B m (f i)) : Matches A B m (∑ i ∈ s, f i) :=
  iff_commute.mpr (Commute.sum_right _ _ _ fun i hi => iff_commute.mp (h i hi))

theorem of_beta {p : X} {n : TiltIndex → R} {G : TiltMetric R}
    (h : Matches A B m (tiltBeta p n)) (hu : TiltUnit G p n) :
    Matches A B m (G (tiltCovector p) (tiltCovector p)) := by
  have k := h.sq.neg
  rwa [show tiltBeta p n ^ 2 = _ from hu,neg_neg] at k

end Matches

theorem matches_beta {n : TiltIndex → R} (p : X) (hn : ∀ i, Matches A B m (n i)) :
    Matches A B m (tiltBeta p n) :=
  (hn none).sub (Matches.sum fun i _ => (hn (some i)).smul (p i))

theorem matches_tilt {p : X} {n : TiltIndex → R} {G : TiltMetric R}
    (hu : TiltUnit G p n) (hn : ∀ i, Matches A B m (n i)) :
    Matches A B m (G (tiltCovector p) (tiltCovector p)) :=
  (matches_beta p hn).of_beta hu

#print axioms Matches.iff_commute
#print axioms Matches.commute
#print axioms Matches.of_beta
#print axioms matches_tilt
end Algebra
end ADM.Slice.Coupling
