import EinsteinVertexCurve
import EinsteinVertexForm

/-! Take out the exact factor t from Γ(δ+tη), and differentiate the
remaining connection once. This avoids any pointwise division by t. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

theorem jet_sum {f : I → ℝ → R} {u : I → R}
    (h : ∀ i, JetVariation (f i) (u i)) :
    JetVariation (fun t => ∑ i, f i t) (∑ i, u i) := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

theorem gradient_second (h : Tensor R) :
    gradient (secondMetric h) = squareJet (half R) h (gradient h) := by
  funext i
  have e : gradient (secondMetric h) i = (half R) • dT chart i (act h h) := by
    funext j k
    simp only [gradient,secondMetric,dT,Pi.smul_apply,Derivation.map_smul,
      half,smul_eq_mul,← Algebra.smul_def]
  rw [e,dT_act]
  rfl

theorem raised_delta (G : Connection R) : raised delta G = G := by
  funext a i j
  simp [raised,delta]

/-- Normalized connection. Equal to Γ/t off the origin near t=0. -/
def slope (η : ℝ → Tensor R) (t : ℝ) : Connection R :=
  levi chart (η t) (g (curve η t)).b

theorem slope_raised (η : ℝ → Tensor R) (t : ℝ) :
    slope η t = raised (g (curve η t)).b (first (half R) (gradient (η t))) := rfl

theorem slope_zero (η : ℝ → Tensor R) :
    slope η 0 = first (half R) (gradient (η 0)) := by
  rw [slope_raised,curve_zero,HJ.origin_inverse,raised_delta]

theorem connection_factor {η : ℝ → Tensor R} {t : ℝ} (ha : Admissible (metricPath η t)) :
    (g (curve η t)).G = (algebraMap ℝ R t) • slope η t := by
  have e : (g (curve η t)).q = metricPath η t := by
    change (unpack (curve η t).val).1 = _
    rw [curve_eq ha,unpack_pack]
  have s : gradient (metricPath η t) = (algebraMap ℝ R t) • gradient (η t) := by
    rw [metricPath,gradient_add,gradient_smul]
    have d : gradient delta = 0 := funext fun i => dT_delta i
    rw [d,zero_add]
  change raised (g (curve η t)).b (first (half R) (gradient (g (curve η t)).q)) = _
  rw [e,s,first_mul,raised_mul₂,slope_raised]

namespace ExpJet
variable {h : Tensor R} {η : ℝ → Tensor R} (j : ExpJet h η)
include j

theorem lower (a i k : I) :
    JetVariation (fun t => first (half R) (gradient (η t)) a i k)
      (first (half R) (squareJet (half R) h (gradient h)) a i k) := by
  rw [← gradient_second]
  simpa only [first,gradient,dT,zero_mul,zero_add] using
    (JetVariation.const (half R)).mul
      ((((j.velocity a k).d i).add ((j.velocity a i).d k)).sub ((j.velocity i k).d a))

theorem slope_jet (a i k : I) :
    JetVariation (fun t => slope η t a i k) (cross (half R) h (gradient h) a i k) := by
  let U := first (half R) (gradient h)
  let V := first (half R) (squareJet (half R) h (gradient h))
  have e : JetVariation (fun t => slope η t a i k)
      (raised (-h) U a i k + raised delta V a i k) := by
    simp only [slope_raised,raised,← sum_add_distrib]
    apply jet_sum
    intro l
    simpa only [j.start,curve_zero,HJ.origin_inverse,U,V,Pi.neg_apply]
      using (j.inverse a l).mul (j.lower l i k)
  have n : raised (-h) U a i k = -raised h U a i k := by
    unfold raised
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun _ _ => _root_.neg_mul _ _
  rw [n,raised_delta,add_comm,← sub_eq_add_neg] at e
  exact e

end ExpJet

#print axioms gradient_second
#print axioms connection_factor
#print axioms ExpJet.slope_jet
end ADM.Quantum.EinsteinVertex
