import TorusGravitonCentralBase

/-! # Finite-band observables and events commute with every disjoint test -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


/-- This is the double commutant of the selected pair matrix units.
A support test alone is weaker, since it allows non-pair spectators. -/
def Built (S : Finset Site) (A : End) : Prop :=
  ∀ B, (∀ i ∈ S, ∀ k l, Commute (restricted i k l) B) → Commute A B

theorem Built.mono (ha : Built S A) (hst : S ⊆ T) : Built T A :=
  fun B h => ha B (fun i hi => h i (hst hi))

theorem Built.commutes (ha : Built S A) (hb : Supported T B) (h : Disjoint S T) :
    Commute A B :=
  ha B (fun i hi => hb i (Finset.disjoint_left.mp h hi))

theorem Built.supported (ha : Built S A) : Supported S A := by
  intro i hi k l
  exact (ha _ (fun j hj a b =>
    restricted_commute (show j ≠ i from fun e => hi (e ▸ hj)) a b k l)).symm

theorem Built.add (ha : Built S A) (hb : Built S B) : Built S (A+B) :=
  fun _ h => (ha _ h).add_left (hb _ h)

theorem Built.mul (ha : Built S A) (hb : Built S B) : Built S (A*B) :=
  fun _ h => (ha _ h).mul_left (hb _ h)

theorem Built.adjoint (ha : Built S A) : Built S A.adjoint := by
  intro B hb
  have h : Commute A B.adjoint := ha B.adjoint fun i hi k l => by
    simpa only [restricted_adjoint] using adj_comm (hb i hi l k)
  simpa only [ContinuousLinearMap.adjoint_adjoint] using adj_comm h

theorem Built.smul (ha : Built S A) (z : ℂ) : Built S (z • A) :=
  fun _ h => scale_comm (ha _ h) z

theorem Built.sum {ι : Type} (u : Finset ι) (F : ι → End)
    (hf : ∀ i ∈ u, Built S (F i)) : Built S (∑ i ∈ u, F i) :=
  fun B h => Commute.sum_left u F B fun j hj => hf j hj B h

theorem Built.quadrature (ha : Built S A) : Built S (Pair.quadrature A) :=
  (ha.add ha.adjoint).smul _

theorem built_restricted (hi : i ∈ S) (k l : ℕ) : Built S (restricted i k l) :=
  fun _ h => h i hi k l

theorem built_down (hi : i ∈ S) (n : ℕ) : Built S (down i n) :=
  Built.sum _ _ (fun k _ => built_restricted hi k (k+1))

theorem built_collective (S : Finset Site) (F : Site → End) (h : ∀ i ∈ S, Built S (F i)) :
    Built S (collective S F) := (Built.sum S F h).smul _

theorem built_reader (n : ℕ) : Built (band n) (reader n) :=
  (built_collective (band n) (fun i => down i n) fun _ hi => built_down hi n).quadrature

theorem built_phaseMeter (n : ℕ) : Built (wedge n) (phaseMeter n) :=
  (built_collective (wedge n) (rotated n) fun _ hi =>
    (built_down hi n).smul _).quadrature

theorem reader_commute (ha : Supported S A) (hd : Disjoint (band n) S) :
    Commute (reader n) A := (built_reader n).commutes ha hd

theorem phaseMeter_commute (ha : Supported S A) (hd : Disjoint (wedge n) S) :
    Commute (phaseMeter n) A := (built_phaseMeter n).commutes ha hd

theorem Built.measurement (ha : Built S A) (m : ℕ) (k : Fin (m+1)) :
    Built S (Sample.measurement A m k) := fun B h =>
  (Joint.effect_comm (ha B h).symm m k.val).symm

theorem Built.event (ha : Built S A) (m : ℕ) (U : Finset (Fin (m+1))) :
    Built S (Sample.event A m U) :=
  Built.sum U (Sample.measurement A m) fun k _ => ha.measurement m k

theorem Built.jointMeasurement (ha : Built S A) (hb : Built T B)
    (m : ℕ) (p : Joint.Outcome m) :
    Built (S ∪ T) (Joint.measurement A B m p) :=
  ((ha.measurement m p.1).mono Finset.subset_union_left).mul
    ((hb.measurement m p.2).mono Finset.subset_union_right)

theorem Built.jointEvent (ha : Built S A) (hb : Built T B)
    (m : ℕ) (U : Finset (Joint.Outcome m)) :
    Built (S ∪ T) (Joint.event A B m U) :=
  Built.sum U (Joint.measurement A B m) fun p _ => ha.jointMeasurement hb m p

/-- The support is independent of resolution and classical postprocessing. -/
theorem built_detector (n m : ℕ) (U : Finset (Joint.Outcome m)) :
    Built (band n ∪ wedge n) (Joint.event (reader n) (phaseMeter n) m U) :=
  (built_reader n).jointEvent (built_phaseMeter n) m U

#print axioms reader_commute
#print axioms phaseMeter_commute
#print axioms built_detector

end ADM.Quantum.Osgood.Pair.Central
