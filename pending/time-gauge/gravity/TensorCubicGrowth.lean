import TensorCubicPlane
import LatticeTTSpan

/-! # Uniform growth of the actual cubic vertex over the full lattice -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
theorem angular_bound : ∃ D : ℝ, 0 < D ∧
    ∀ p q r : Lattice, ∀ A B C : Tensor ℝ, ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → ‖C‖ ≤ 2 →
      ∀ S : ℝ, 0 < S → LatticeTT.freq p ≤ S → LatticeTT.freq q ≤ S →
      LatticeTT.freq r ≤ S → |angular p q r A B C| ≤ D*S^2 := by
  obtain ⟨d,hd,f⟩ := factor_bound
  refine ⟨6*d,by positivity,fun p q r A B C a b c S hs hp hq hr => ?_⟩
  unfold angular
  have e := abs_add_le (EinsteinVertex.factor A B C q r) (EinsteinVertex.factor A C B r q)
  have e1 := (abs_add_le _ (EinsteinVertex.factor B A C p r)).trans
    (add_le_add e le_rfl)
  have e2 := (abs_add_le _ (EinsteinVertex.factor B C A r p)).trans
    (add_le_add e1 le_rfl)
  have e3 := (abs_add_le _ (EinsteinVertex.factor C A B p q)).trans
    (add_le_add e2 le_rfl)
  have e4 := (abs_add_le _ (EinsteinVertex.factor C B A q p)).trans
    (add_le_add e3 le_rfl)
  apply e4.trans
  linarith only [f A B C a b c S q r hs hq hr,f A C B a c b S r q hs hr hq,
    f B A C b a c S p r hs hp hr,f B C A b c a S r p hs hr hp,
    f C A B c a b S p q hs hp hq,f C B A c b a S q p hs hq hp]

theorem V_bound : ∃ D : ℝ, 0 < D ∧ ∀ g : Triad, |V g| ≤ D * (frequencies g).sum^2 := by
  obtain ⟨D,d,F⟩ := angular_bound
  refine ⟨D,d,fun g => ?_⟩
  have hp := forward_ne g.a.1.property
  have hq := forward_ne g.b.1.property
  have hr := neg_ne_zero.mpr (forward_ne g.d.1.property)
  have tr : g.a.1.val+g.b.1.val+ -g.d.1.val = 0 := by rw [g.sum,add_neg_cancel]
  have h := (frequencies g).positive
  have f := F g.a.1.val g.b.1.val (-g.d.1.val) _ _ _ (pol_bound hp g.a.2) (pol_bound hq g.b.2) (pol_bound hr g.d.2)
    _ h
  have a := (frequencies g).hx
  have b := (frequencies g).hy
  have c := (frequencies g).hz
  have h1 : LatticeTT.freq g.a.1.val ≤ (frequencies g).sum :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right b.le) c.le
  have h2 : LatticeTT.freq g.b.1.val ≤ (frequencies g).sum :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left a.le) c.le
  have h3 : LatticeTT.freq (-g.d.1.val) ≤ (frequencies g).sum := by
    rw [frequency_neg]
    exact le_add_of_nonneg_left (add_pos a b).le
  unfold V planeMode
  rw [← reflect_cos g.d.1.val g.d.2,vertex_closed tr hp hq hr,abs_mul,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg _)
    (by linarith [Real.abs_sin_le_one (Real.pi/2+Real.pi/2+Real.pi/2)])) (f h1 h2 h3)

#print axioms angular_bound
#print axioms V_bound

end Window

end ADM.Quantum.HJ.TensorCubic
