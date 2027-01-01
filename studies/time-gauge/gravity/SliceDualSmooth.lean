import SliceDualBlock

/-! # Smoothness at covered events follows from the frame data alone -/
noncomputable section
namespace ADM.Slice.Dual

open Filter Set
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {f : Frame} {z : Jet} {p : V} {S : Finset X} {A : Surface} {x : X} {t : ℝ}

/-- Raising an arbitrary spacetime covector using one frozen immersion
differential and the varying normal and inverse spatial metric. -/
def raiseAt (f : Frame) (L : J) (p : V) : (V →L[ℝ] ℝ) →L[ℝ] V :=
  -((ContinuousLinearMap.apply ℝ ℝ (f.n (p,L))).smulRight (f.n (p,L))) +
    L.comp ((f.up (p,L)).comp ((ContinuousLinearMap.compL ℝ X V ℝ).flip L))

/-- All admissible choices of L yield the same event inverse. -/
theorem raiseAt_eq {L : J} (hz : (p,L) ∈ f.dom) : raiseAt f L p = (f.g p).inverse := by
  apply ContinuousLinearMap.ext
  intro l
  have he := f.split_formula hz ((f.g p).inverse l)
  change (f.g p).inverse l =
    (-f.g p ((f.g p).inverse l) (f.n (p,L))) • f.n (p,L) +
      L (f.up (p,L) ((f.g p ((f.g p).inverse l)).comp L)) at he
  rw [lower_raise (show Covered f p from ⟨L,hz⟩), neg_smul] at he
  exact he.symm

private theorem smooth_linear {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {T : V → B →L[ℝ] V}
    (hs : ∀ l, ContDiffAt ℝ ∞ (fun q => T q l) p) : ContDiffAt ℝ ∞ T p := by
  let e := Module.finBasis ℝ B
  let Φ (i : Fin (Module.finrank ℝ B)) :=
    ContinuousLinearMap.smulRightL ℝ B V (LinearMap.toContinuousLinearMap (e.coord i))
  have he : T = fun q => ∑ i, Φ i (T q (e i)) := by
    funext q
    apply ContinuousLinearMap.ext
    intro l
    rw [ContinuousLinearMap.sum_apply]
    change T q l = ∑ i, e.repr l i • T q (e i)
    simp only [← map_smul,← map_sum,e.sum_repr]
  rw [he]
  exact ContDiffAt.sum fun i _ => (Φ i).contDiff.contDiffAt.comp p (hs (e i))

theorem raising_smooth (hp : Covered f p) :
    ContDiffAt ℝ ∞ (fun q => (f.g q).inverse) p := by
  obtain ⟨L,hL⟩ := hp
  have hj : ContDiffAt ℝ ∞ (fun q : V => (q,L)) p :=
    contDiffAt_id.prodMk contDiffAt_const
  have hn := (f.smoothAt hL).comp p hj
  have hu := (f.upAt hL).comp p hj
  have hs : ContDiffAt ℝ ∞ (raiseAt f L) p := by
    apply smooth_linear
    intro l
    exact ((l.contDiff.contDiffAt.comp p hn).smul hn).neg.add
      (L.contDiff.contDiffAt.comp p (hu.clm_apply (contDiffAt_const (c := l.comp L))))
  apply hs.congr_of_eventuallyEq
  filter_upwards [hj.continuousAt.eventually (f.isOpen.eventually_mem hL)] with q hq
  exact (raiseAt_eq hq).symm

theorem twice (hp : Covered f p) : (f.g p).inverse.inverse = f.g p :=
  ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext (raise_lower hp))
    (ContinuousLinearMap.ext (lower_raise hp))

/-- The metric itself is automatically smooth on all covered events. -/
theorem ambient_smooth (hp : Covered f p) : ContDiffAt ℝ ∞ f.g p := by
  have hi : (f.g p).inverse.IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (g := f.g p)
      (ContinuousLinearMap.ext (raise_lower hp)) (ContinuousLinearMap.ext (lower_raise hp))
  have hi' : ContDiffAt ℝ ∞ (fun A : (V →L[ℝ] ℝ) →L[ℝ] V => A.inverse)
      (f.g p).inverse := hi.contDiffAt_map_inverse
  have hh := hi'.comp p (raising_smooth hp)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(covered_open f).eventually_mem hp] with q hq
  exact (twice hq).symm

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem inverse_entry_smooth (hp : Covered f p) (i : Pair.Index) :
    ContDiffAt ℝ ∞ (Function.uncurry (Pair.inverseReads (inverse f E) i)) p :=
  inverse_smooth E hp (ambient_smooth hp) _ _

theorem metric_entry_smooth (hp : Covered f p) (i : Pair.Index) :
    ContDiffAt ℝ ∞ (Function.uncurry (Pair.metricReads (metric f E) i)) p :=
  (((ambient_smooth hp).clm_apply (contDiffAt_const (c := tiltAxis i.1))).clm_apply
    (contDiffAt_const (c := tiltAxis i.2))).smul (contDiffAt_const (c := (1 : Pair.Op E)))

#print axioms raiseAt_eq
#print axioms raising_smooth
#print axioms ambient_smooth
#print axioms inverse_entry_smooth
#print axioms metric_entry_smooth
end ADM.Slice.Dual
