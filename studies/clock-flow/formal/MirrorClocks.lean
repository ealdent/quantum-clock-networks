import ClockFlow.MirrorFour
import ClockFlow.PhaseDiskStationary

/-! Direct statements about the specified stationary clock source and three resident tests. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}

open PhaseLaw (Pair swapLevels)
open Shifts Interference

def rates (J : Type*) [Fintype J] [DecidableEq J] :=
  fit J (reading true) (reading false) first swapLevels Shifts.mixture

theorem clock (x : rates J a b c) : region (bias a) (bias b) (bias c) :=
  necessary first_allowed.1 (PhaseLaw.allowed false).1 PhaseDisk.opposite
    (reading_ok true).complete (reading_ok false).complete x

theorem exact : rates (Pair × Bool) a b c ↔ region (bias a) (bias b) (bias c) :=
  classification mix_density first_allowed.1 (PhaseLaw.allowed false).1
    (PhaseLaw.steady true) (PhaseLaw.steady false) PhaseDisk.opposite
    (reading_ok true).complete (reading_ok false).complete

theorem one_percent (x : rates J a b c) (i : a≤1/100) (j : b≤1/100) : 2401/2500≤c := by
  have e := calibration (clock x) i j (by norm_num)
  norm_num at e
  exact e

theorem sharp : rates (Pair × Bool) (1/100) (1/100) (2401/2500) ∧
    rates (Pair × Bool) (1/4) (1/4) (1/4) :=
  ⟨exact.mpr (by norm_num [region,bias]),exact.mpr optimum⟩

theorem legal (U : Operator Pair) (u : Conserving.allowed H U) :
    GroundRelation.density (archive (PhaseLaw.through (reading true) (reading false) U)
      Shifts.mixture) ∧
    Coherence.system (H ())*archive (PhaseLaw.through (reading true) (reading false) U)
      Shifts.mixture=0 ∧
    IsStarProjection (PhaseLaw.reject (reading true) (reading false) U) ∧
    Commute (Coherence.system (H ())) (PhaseLaw.reject (reading true) (reading false) U) ∧
    Answer.dot (archive (PhaseLaw.through (reading true) (reading false) U) Shifts.mixture)
      (PhaseLaw.reject (reading true) (reading false) U)=0 := by
  have b := (reading_ok true).complete
  have c := (reading_ok false).complete
  have a := (u.2 ()).symm
  have v (t : Bool) (i : Answers) : Commute (H ()) (reading t i) :=
    (central_iff.mp (Twin.fits_both t i).1 _ ⟨(),Or.inl rfl⟩).symm
  refine ⟨Order.archive_density (PhaseLaw.complete_through b c u.1) mix_density,?_,
    PhaseLaw.sharp b c u.1,PhaseLaw.legal _ _ _ Coherence.balanced_charge (v true) (v false) a,
    PhaseLaw.zero b c u.1 mix_density.1.nonneg⟩
  apply Coherence.archive_kernel _ mix_constraint
  intro i
  unfold PhaseLaw.through Coherence.superpose
  split
  · exact ((v true _).mul_right a).smul_right _
  exact (v false _).smul_right _

theorem compose : Conserving.allowed H (first*swapLevels) ∧
    Conserving.allowed H (swapLevels*first) := by
  have i := first_allowed
  have j : Conserving.allowed H swapLevels := PhaseLaw.allowed false
  exact ⟨⟨(unitary _).mul_mem i.1 j.1,fun x => (i.2 x).mul_left (j.2 x)⟩,
    ⟨(unitary _).mul_mem j.1 i.1,fun x => (j.2 x).mul_left (i.2 x)⟩⟩

end ClockFlow.MirrorRegion
