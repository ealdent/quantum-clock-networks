import TorusMovingStep
import TorusMovingUpperChange

/-! # Local comparison at fixed displacement, uniform in all momenta -/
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

open Strong (strength_nn displacement_le h1_le)

theorem shear_fixed (he : d-z = d'-z') : shearGap d z = shearGap d' z' := by
  unfold shearGap
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : qGap d z j = qGap d' z' j := congrArg (fun v : Input => v.2.1.1 j) he
  have hp : pGap d z j = pGap d' z' j := congrArg (fun v : Input => v.2.2.1 j) he
  rw [hq,hp]

theorem step_price {D Y y X A B : ℝ} (hK : 1 ≤ K)
    (hC : 0 < C) (hδ : 0 ≤ δ) (hY : 0 ≤ Y) (hx : 0 ≤ X)
    (hx' : X ≤ Y) (hw : X ≤ K*y) (ha : A ≤ K*Y) (hb : B ≤ K*δ*Y)
    (h : D ≤ C*(B + δ*(A+X))*X) :
    D ≤ C*(2*K+1)*K * δ * Y * (y + δ * Y) := by
  have hk := zero_lt_one.trans_le hK
  refine h.trans ?_
  calc
    _ ≤ C*(K*δ*Y + δ*(K*Y+Y))*(K*(y + δ*Y)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add hb (mul_le_mul_of_nonneg_left (add_le_add ha hx') hδ)) hC.le)
        (hw.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hk.le))
        hx (by positivity)
    _ = _ := by ring

theorem energy_step (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      let d := p.1.1
      let z := p.1.2
      let d' := p.2.1
      let z' := p.2.2
      d.1 = z.1 → d'.1 = z'.1 → d-z = d'-z' →
      |energy u d' z' - energy u d z| ≤
        C * travel d z d' z' * strength d z *
          (sqrt (energy u d z) + travel d z d' z' * strength d z) := by
  obtain ⟨b⟩ := TorusAtlas.gauge_exists u
  obtain ⟨K,hK,h⟩ := step_data b
  obtain ⟨C,hC,hc⟩ := nonkinetic_diff b
  obtain ⟨D,hD,hk⟩ := kinetic_local b
  have hk₀ := zero_lt_one.trans_le hK
  refine ⟨C*(2*K+1)*K + D,by positivity,?_⟩
  filter_upwards [h,hc,hk] with p hp hq hs
  dsimp only
  intro hr ht he
  obtain ⟨hd,hd',hb⟩ := hp hr ht he
  have hx := congrArg (fun v : Input => frame v.2.1) he
  have hw := step_price hK hC (travel_nn _ _ _ _) (strength_nn _ _)
    (first_nn _) ((h1_le _).trans (displacement_le _ _)) hd.first hd.strong
    ((le_add_of_nonneg_right (W_nonneg _)).trans hb) (hq hx)
  have hu := hs hr ht he
  conv_lhs => rw [hd.eq,hd'.eq,corrected,corrected,shear_fixed he,add_sub_add_right_eq_sub]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2]

#print axioms shear_fixed
#print axioms step_price
#print axioms energy_step

end ADM.Quantum.Motion.Moving
