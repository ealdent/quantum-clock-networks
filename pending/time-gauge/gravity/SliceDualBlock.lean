import SliceDualMetric

/-! # The two inverse laws for the marked spacetime block -/
noncomputable section
namespace ADM.Slice.Dual

open Filter Set
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {f : Frame} {z : Jet} {p : V} {S : Finset X} {A : Surface} {x : X} {t : ℝ}

/-- Raising the first coordinate covector, expanding the resulting vector
in the marked basis, and lowering it again. -/
theorem scalar_left (hp : Covered f p) (i j : TiltIndex) :
    ∑ k, scalar f p (tiltAxis i) (tiltAxis k) * f.g p (tiltAxis k) (tiltAxis j) =
      if i = j then 1 else 0 := by
  simp only [scalar_apply hp, row_axis]
  have he := congrArg (fun v => f.g p v (tiltAxis j))
    (expand ((f.g p).inverse (Pair.component i)))
  simpa only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul, lower_raise hp, component_axis] using he

theorem scalar_right (hp : Covered f p) (i j : TiltIndex) :
    ∑ k, f.g p (tiltAxis i) (tiltAxis k) * scalar f p (tiltAxis k) (tiltAxis j) =
      if i = j then 1 else 0 := by
  have hs : ∀ v w, f.g p v w = f.g p w v := by
    obtain ⟨L,hL⟩ := hp
    exact f.sym _ hL
  simp only [eq_comm (a := i) (b := j)]
  rw [← scalar_left hp j i]
  apply Finset.sum_congr rfl
  intro k _
  rw [hs (tiltAxis i), scalar_symm f p (tiltAxis k), mul_comm]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem block_inverse (hp : Covered f (t,x)) :
    metric f E t x * tiltMatrix (inverse f E t x) = 1 ∧
    tiltMatrix (inverse f E t x) * metric f E t x = 1 := by
  have he (i j : TiltIndex) : tiltMatrix (inverse f E t x) i j =
      scalar f (t,x) (tiltAxis i) (tiltAxis j) • (1 : Pair.Op E) := rfl
  have hm (a b : ℝ) : (a • (1 : Pair.Op E)) * (b • (1 : Pair.Op E)) = (a*b) • (1 : Pair.Op E) := by
    rw [smul_mul_assoc,one_mul,smul_smul]
  constructor
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,metric_apply,he,hm,← Finset.sum_smul,scalar_right hp,Matrix.one_apply]
    split <;> simp
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,metric_apply,he,hm,← Finset.sum_smul,scalar_left hp,Matrix.one_apply]
    split <;> simp

/-- A covered event suffices for a whole neighborhood in its time coordinate.
No uniform width in the spatial label is assumed. -/
theorem local_of_covered (hc : ∀ x, Covered f (t,x)) :
    Pair.LocalInverse (inverse f E) (metric f E) t := by
  intro x
  have hd : ContinuousAt (fun s : ℝ => (s,x)) t := continuousAt_id.prodMk_nhds continuousAt_const
  exact (hd.eventually ((covered_open f).eventually_mem (hc x))).mono
    fun _ hp => block_inverse E hp

theorem localInverse (ht : ∀ x, jet (fun y : X => (t,y)) x ∈ f.dom) :
    Pair.LocalInverse (inverse f E) (metric f E) t :=
  local_of_covered E (fun x => covered_of_jet (ht x))

#print axioms scalar_left
#print axioms scalar_right
#print axioms block_inverse
#print axioms localInverse
end ADM.Slice.Dual
