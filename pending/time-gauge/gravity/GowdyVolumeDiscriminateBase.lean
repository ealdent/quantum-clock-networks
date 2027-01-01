import GowdyVolumeConvex
import GowdyVolumeMoving
import GowdyVolumeAccel

/-! # From opposite curvatures of a clock mean to one measurable threshold -/
noncomputable section
namespace ADM.Gowdy.VolumeDiscriminate
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeAccel VolumeFlow VolumeConvex VolumeTrace
open Set MeasureTheory ArealWindow
open ArealFourier (fourier tensor)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B : Model E} {x z : Kin E} {a b r l R : ℝ}

theorem midpoint {f g : ℝ → ℝ} {d h : ℝ}
    (hf : StrictConcaveOn ℝ (Ioo (a-d) (a+d)) f) (hg : ConvexOn ℝ univ g)
    (ha : f a = g a) (hh : 0 < h) (hd : h < d) :
    f (a-h) + f (a+h) < g (a-h) + g (a+h) := by
  have hp : 0 < (1/2:ℝ) := by norm_num
  have ho : 1/2 + 1/2 = (1:ℝ) := by norm_num
  have hn : (1/2:ℝ) * (a-h) + 1/2 * (a+h) = a := by ring
  have hu := hf.2 (show a-h ∈ Ioo (a-d) (a+d) by constructor <;> linarith)
    (show a+h ∈ Ioo (a-d) (a+d) by constructor <;> linarith) (by linarith) hp hp ho
  have hv := hg.2 (mem_univ (a-h)) (mem_univ (a+h)) hp.le hp.le ho
  simp only [smul_eq_mul,hn] at hu hv
  linarith

def above (A : Model E) (a : ℝ) (x : Kin E) (b c : ℝ) :=
  ‖right c (fourier ((history A).U a b x))‖^2

theorem detect {u v : ℝ}
    (hA : ∀ t, First (fourier ((history A).U a t x)))
    (hB : ∀ t, First (fourier ((history B).U a t x)))
    (hh : clock A a x u + clock A a x v < clock B a x u + clock B a x v) :
    ∃ c, above A a x u c + above A a x v c < above B a x u c + above B a x v c := by
  by_contra! h
  have hi (T : Model E) t (he : First (fourier ((history T).U a t x))) :=
    (first_iff _).mp he
  apply hh.not_ge
  unfold clock
  rw [readout_eq (hB u),readout_eq (hB v),readout_eq (hA u),readout_eq (hA v),
    ← integral_add (hi B u (hB u)) (hi B v (hB v)),
    ← integral_add (hi A u (hA u)) (hi A v (hA v))]
  refine integral_mono ((hi B u (hB u)).add (hi B v (hB v)))
    ((hi A u (hA u)).add (hi A v (hA v))) fun c => ?_
  have hc := h c
  unfold above at hc
  simp only [centered,LinearIsometryEquiv.norm_map]
  linarith only [hc]

#print axioms midpoint
#print axioms above
#print axioms detect

end ADM.Gowdy.VolumeDiscriminate
