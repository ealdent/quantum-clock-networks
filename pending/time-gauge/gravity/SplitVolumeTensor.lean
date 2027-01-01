import SplitVolumeStretch
import ADMSylvester

/-! # The pullback of a smooth spatial metric by the sine stretch -/

noncomputable section
namespace ADM.Split.Finite.GNS.Stretch
open TorusSpace ADM.Quantum
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {a : ℝ} (ha : |a| < 1)

/-- Pull back both covariant indices, including the mixed entries. -/
def pullTensor (q : Tensor R) : Tensor R := fun i j =>
  (if i = 0 then J a else 1) * (if j = 0 then J a else 1) * σ ha (q i j)

def tensorValue (q : Tensor R) (x u v : Point) : ℝ :=
  ∑ i : I, ∑ j : I, eval x (q i j) * u i * v j

/-- This is the geometric pullback on every pair of tangent vectors. -/
theorem pullTensor_eval (q : Tensor R) (x u v : Point) :
    tensorValue (pullTensor ha q) x u v =
      tensorValue q (φ a x) (fderiv ℝ (φ a) x u) (fderiv ℝ (φ a) x v) := by
  unfold tensorValue
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pullTensor,map_mul,σ_eval,dφ,apply_ite (eval x),map_one]
  ring

theorem pullTensor_sym {q : Tensor R} (hs : Sym q) : Sym (pullTensor ha q) := by
  intro i j
  rw [pullTensor,pullTensor,hs i j,mul_comm (if i = 0 then J a else 1)]

theorem pullTensor_minor (q : Tensor R) :
    minor₂ (pullTensor ha q) = J a ^ 2 * σ ha (minor₂ q) := by
  simp [minor₂,pullTensor]
  ring

theorem pullTensor_det (q : Tensor R) :
    det (pullTensor ha q) = J a ^ 2 * σ ha (det q) := by
  simp [det,pullTensor]
  ring

private theorem pos_scale (f : R) (h : ∀ x, 0 < eval x f) (x : Point) :
    0 < eval x (J a ^ 2 * σ ha f) := by
  rw [map_mul,map_pow]
  exact mul_pos (pow_pos (J_pos ha x) _) (σ_pos ha _ h x)

theorem pullTensor_admissible {q : Tensor R} (hq : Admissible q) :
    Admissible (pullTensor ha q) := by
  refine ⟨pullTensor_sym ha hq.1, ?_, ?_, ?_⟩
  · simpa only [pullTensor,if_pos rfl,sq] using pos_scale ha _ hq.2.1
  · rw [pullTensor_minor]
    exact pos_scale ha _ hq.2.2.1
  · unfold Torus.PositiveDet
    rw [pullTensor_det]
    exact pos_scale ha _ hq.2.2.2

theorem pullTensor_positive {q : Tensor R} (hq : ∀ x, (atPoint q x).PosDef) (x : Point) :
    (atPoint (pullTensor ha q) x).PosDef :=
  (admissible_iff _).mp (pullTensor_admissible ha ((admissible_iff _).mpr hq)) x

#print axioms pullTensor
#print axioms tensorValue
#print axioms pullTensor_eval
#print axioms pullTensor_sym
#print axioms pullTensor_minor
#print axioms pullTensor_det
#print axioms pullTensor_admissible
#print axioms pullTensor_positive

end ADM.Split.Finite.GNS.Stretch
