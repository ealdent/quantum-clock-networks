import TorusMovingControl
import TorusMovingBend

/-! # Poincaré estimate including the five free zero modes -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

open TorusModuli (uniform uniform_pair)
open TorusAtlas (frame_apply)

theorem first_nn (X : Tensor R) : 0 ≤ H1 X := add_nonneg (M_nonneg _) (G_nonneg _)

theorem shear_zero (d z : Input) :
    M (uniform (d.2.1.1-z.2.1.1))^2 ≤ shearGap d z := by
  rw [M_sq,uniform_pair,shearGap]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [qGap,Pi.sub_apply,← sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem erase_constant (x : Coord) :
    G (frame x) = G (frame (high x)) := by
  have hd (i : I) : dT chart i (frame x) = dT chart i (frame (high x)) := by
    funext j k
    have he : chart.d i (uniform x.1 j k) = 0 := by
      rw [TorusModuli.uniform,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]
    simp only [frame_apply,dT,Pi.add_apply,map_add,he,high,zero_add]
    simp [TorusModuli.uniform,Derivation.map_smul]
  apply (sq_eq_sq₀ (G_nonneg _) (G_nonneg _)).mp
  rw [G_sq_sum,G_sq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hd]

theorem first_sq (d z : Input) :
    H1 (displacement d z)^2 ≤ 2*shearGap d z + 8*G (displacement d z)^2 := by
  let x := d.2.1-z.2.1
  have he : frame x = uniform x.1 + frame (high x) := by
    simp [frame_apply,high]
  have hb : M (frame x) ≤ M (uniform x.1) + G (frame x) := by
    conv_lhs => rw [he]
    rw [erase_constant]
    exact (M_add _ _).trans (add_le_add le_rfl
      (M_le_G_of_avg (high_avg _)))
  have hu : M (uniform x.1)^2 ≤ shearGap d z := shear_zero d z
  change (M (frame x)+G (frame x))^2 ≤ 2*shearGap d z + 8*G (frame x)^2
  apply (pow_le_pow_left₀ (add_nonneg (M_nonneg _) (G_nonneg _))
    (add_le_add hb (le_refl (G (frame x)))) 2).trans
  nlinarith only [hu,sq_nonneg (M (uniform x.1)-2*G (frame x))]

#print axioms first_nn
#print axioms shear_zero
#print axioms erase_constant
#print axioms first_sq

end ADM.Quantum.Motion.Moving
