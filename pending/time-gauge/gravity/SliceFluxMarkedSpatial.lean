import SliceFluxMarkedJet

/-! # Advection of the height by a varying spatial component -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

theorem adv_add_field (X Y : Vec R) (f : R) :
    adv (X+Y) f = adv X f + adv Y f := by
  simp only [adv,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem adv_sub_field (X Y : Vec R) (f : R) :
    adv (X-Y) f = adv X f - adv Y f := by
  simp only [adv,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem adv_add_height (X : Vec R) (f g : R) :
    adv X (f+g) = adv X f + adv X g := by
  simp only [adv,map_add,mul_add,Finset.sum_add_distrib]

private theorem adv_twice (X Y : Vec R) (f : R) :
    adv X (adv Y f) = (∑ j, adv X (Y j) * chart.d j f) +
      ∑ j, ∑ i, X i * Y j * chart.d i (chart.d j f) := by
  simp only [adv,map_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem adv_flow (X Y : Vec R) (f : R) :
    adv X (adv Y f) - adv Y (adv X f) = adv (flowBracket X Y) f := by
  have he : (∑ j, ∑ i, X i * Y j * chart.d i (chart.d j f)) =
      ∑ i, ∑ j, Y j * X i * chart.d j (chart.d i f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chart.commute,mul_comm (X i)]
  rw [adv_twice,adv_twice,he,add_sub_add_right_eq_sub]
  simp only [adv,flowBracket,sub_mul,Finset.sum_sub_distrib]

theorem label_adv_jet {U : ℝ → R} {Z : ℝ → Vec R} {H : R} {V : Vec R}
    (hz : ∀ i, JetVariation (fun s => Z s i) (V i)) (hu : JetVariation U H) :
    JetVariation (fun s => adv (Z s) (U s)) (adv V (U 0) + adv (Z 0) H) := by
  have hp (i : I) := (hz i).mul (hu.d i)
  unfold adv
  rw [← Finset.sum_add_distrib]
  simp only [Fin.sum_univ_three]
  exact ((hp 0).add (hp 1)).add (hp 2)

#print axioms adv_flow
#print axioms label_adv_jet
end ADM.Slice.GraphFlux.ProperNormal
