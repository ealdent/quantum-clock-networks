import SliceDualSmooth

/-! # Scalar lapse normals realize the graph tilt equation -/
noncomputable section
namespace ADM.Slice.Dual

open Filter Set
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {f : Frame} {z : Jet} {p : V} {S : Finset X} {A : Surface} {x : X} {t : ℝ}

variable {F : X → ℝ}

/-- The inverse norm squared of any conormal is the negative of the
square of its contraction with the unit timelike normal. -/
theorem scalar_conormal (hz : z ∈ f.dom) (u : V)
    (ha : ∀ v, row u (z.2 v) = 0) :
    scalar f z.1 u u = -(row u (f.n z))^2 := by
  rw [scalar_apply (covered_of_jet hz), raise_conormal hz ha, map_smul,
    smul_eq_mul, neg_mul, sq]

theorem scalar_graph (hz : jet (slopeGraph F) x ∈ f.dom) (hd : DifferentiableAt ℝ F x) :
    scalar f (F x,x) (tiltCovector (Pair.slope F x)) (tiltCovector (Pair.slope F x)) =
    -(Pair.covector (Pair.slope F x) (f.n (jet (slopeGraph F) x)))^2 := by
  have ha : ∀ v, row (tiltCovector (Pair.slope F x)) ((jet (slopeGraph F) x).2 v) = 0 := by
    rw [row_graph]
    exact Pair.covector_graph hd
  have he := scalar_conormal hz _ ha
  rw [row_graph] at he
  exact he

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem beta (hg : Good f S A) (x : X) (b : X) :
    tiltBeta b (normal f E S A x) = Pair.covector b (f.n (jet A x)) • (1 : Pair.Op E) := by
  rw [← Pair.conormal]
  simp only [normal_eq E hg, smul_smul, ← Finset.sum_smul, ← row_apply, row_graph]

/-- The first jet of F at x is smooth by Good and membership in the marked
set. No global assumption on F or choice of an inverse is needed. -/
theorem tilt_unit (hg : Good f S (slopeGraph F)) (hx : x ∈ S) :
    TiltUnit (inverse f E (F x) x) (Pair.slope F x)
      (normal f E S (slopeGraph F) x) := by
  have hd : DifferentiableAt ℝ F x :=
    (hg.regular.smoothAt hx).fst.differentiableAt (by simp)
  rw [TiltUnit, beta E hg, inverse_apply, scalar_graph (hg.mem hx) hd,
    neg_smul, neg_neg, sq, smul_mul_assoc, one_mul, smul_smul, sq]

/-- The very same event field works for any two admitted points, without
choosing the event inverse using the ambient graph. -/
theorem pair_unit {y : X} (hg : Good f S (slopeGraph F)) (hx : x ∈ S) (hy : y ∈ S) :
    TiltUnit (inverse f E (F x) x) (Pair.slope F x) (normal f E S (slopeGraph F) x) ∧
    TiltUnit (inverse f E (F y) y) (Pair.slope F y) (normal f E S (slopeGraph F) y) :=
  ⟨tilt_unit E hg hx, tilt_unit E hg hy⟩

/-- Insert a center normal from the scalar section representation into the
event-wise unit relation used by the two-point tests. -/
theorem unitAt {h : ℝ} {y z : X} (r : Pair.Tests E h F x y)
    (hg : Good f S (slopeGraph F)) (hz : z ∈ S)
    (hn : r.n r.o z = normal f E S (slopeGraph F) z) :
    r.UnitAt (inverse f E) z := by
  unfold Pair.Tests.UnitAt
  rw [r.base, hn]
  exact tilt_unit E hg hz

theorem good_on {y : X} (ha : Pair.Admissible f t F x y)
    (hs : ∀ z ∈ S, z ∈ insert x (insert y slopeBox)) :
    Good f S (slopeGraph F) := by
  have hd : ContDiff ℝ ∞ (slopeGraph F) := ha.smooth.prodMk contDiff_id
  intro z hz
  have hj : ContDiffAt ℝ ∞ (jet (slopeGraph F)) z :=
    hd.contDiffAt.prodMk (hd.contDiffAt.fderiv_right (by simp))
  exact (hj.continuousAt.eventually (f.isOpen.eventually_mem (ha.dom z (hs z hz)))).mono
    fun _ hq => ⟨hd.contDiffAt,hq⟩

#print axioms scalar_graph
#print axioms beta
#print axioms tilt_unit
#print axioms pair_unit
#print axioms unitAt
#print axioms good_on
end ADM.Slice.Dual
