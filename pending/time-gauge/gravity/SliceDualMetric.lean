import SliceDualBase

/-! # The scalar reference metric and its event-wise inverse on a common fiber -/
noncomputable section
namespace ADM.Slice.Dual

open Filter Set
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {f : Frame} {z : Jet} {p : V} {S : Finset X} {A : Surface} {x : X} {t : ℝ}

/-- Real inverse bilinear form in the marked coordinates. A total definition
returns zero away from the region covered by the frame. -/
def scalar (f : Frame) (p : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  if Covered f p then row.comp ((f.g p).inverse.comp row) else 0

theorem scalar_apply (hp : Covered f p) (u v : V) :
    scalar f p u v = row v ((f.g p).inverse (row u)) := by
  rw [scalar, if_pos hp]
  exact row_symm _ _

theorem scalar_symm (f : Frame) (p u v : V) : scalar f p u v = scalar f p v u := by
  by_cases hp : Covered f p
  · obtain ⟨L,hL⟩ := hp
    have hcov : Covered f p := ⟨L,hL⟩
    have he : f.g p ((f.g p).inverse (row v)) ((f.g p).inverse (row u)) =
        f.g p ((f.g p).inverse (row u)) ((f.g p).inverse (row v)) :=
      f.sym _ hL _ _
    rwa [lower_raise hcov, lower_raise hcov, ← scalar_apply hcov,
      ← scalar_apply hcov] at he
  · simp [scalar, hp]

/-- No regularity of g beyond the frame axioms is used in inversion.
At covered events any supplied smoothness of g transfers to the inverse. -/
theorem scalar_smooth (hp : Covered f p) (hg : ContDiffAt ℝ ∞ f.g p) :
    ContDiffAt ℝ ∞ (scalar f) p := by
  have he : scalar f =ᶠ[𝓝 p] (fun q => row.comp ((f.g q).inverse.comp row)) := by
    filter_upwards [(covered_open f).eventually_mem hp] with q hq
    exact if_pos hq
  have hi := (invertible hp).contDiffAt_map_inverse.comp p hg
  exact (contDiffAt_const.clm_comp (hi.clm_comp contDiffAt_const)).congr_of_eventuallyEq he

/-- The zero value outside Good keeps the total endomorphism on the same
test space as the constraints. Unit-normal claims require admissibility. -/
def normal (f : Frame) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) : Pair.Op E :=
  if Good f S A then Pair.component i (f.n (jet A x)) • (1 : Pair.Op E) else 0

def inverse (f : Frame) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Pair.Field E := fun t x =>
  ((ContinuousLinearMap.smulRightL ℝ V (Pair.Op E)).flip 1).comp (scalar f (t,x))

def metric (f : Frame) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℝ → X → Pair.Block E := fun t x =>
  Matrix.of fun i j => f.g (t,x) (tiltAxis i) (tiltAxis j) • (1 : Pair.Op E)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem normal_eq (hg : Good f S A) (x : X) (i : TiltIndex) :
    normal f E S A x i = Pair.component i (f.n (jet A x)) • (1 : Pair.Op E) := if_pos hg

theorem normal_eq_zero (hg : ¬ Good f S A) (x : X) (i : TiltIndex) :
    normal f E S A x i = 0 := if_neg hg

theorem inverse_apply (f : Frame) (t : ℝ) (x : X) (u v : V) :
    inverse f E t x u v = scalar f (t,x) u v • (1 : Pair.Op E) := rfl

theorem metric_apply (f : Frame) (t : ℝ) (x : X) (i j : TiltIndex) :
    metric f E t x i j = f.g (t,x) (tiltAxis i) (tiltAxis j) • (1 : Pair.Op E) := rfl

theorem inverse_symm (f : Frame) (t : ℝ) (x : X) (u v : V) :
    inverse f E t x u v = inverse f E t x v u := by
  rw [inverse_apply, inverse_apply, scalar_symm f (t,x) u v]

theorem inverse_smooth (hp : Covered f p) (hg : ContDiffAt ℝ ∞ f.g p)
    (u v : V) :
    ContDiffAt ℝ ∞ (fun q : V => inverse f E q.1 q.2 u v) p := by
  simp only [inverse_apply]
  exact (((scalar_smooth hp hg).clm_apply contDiffAt_const).clm_apply contDiffAt_const).smul
    contDiffAt_const

#print axioms scalar_symm
#print axioms normal_eq
#print axioms inverse_symm
#print axioms inverse_smooth
end ADM.Slice.Dual
