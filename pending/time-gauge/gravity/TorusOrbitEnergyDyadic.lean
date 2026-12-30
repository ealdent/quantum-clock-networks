import TorusOrbitEnergyFourier
import TorusInterpolationDyadic

/-! # From dyadic curvature to the true Taylor remainder in physical modes -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


variable {A : ChartState → Tensor R}

def secondTensor (A : ChartState → Tensor R) (d : ChartState) :=
  A d - A (ttRay (1/2) d) - A (ttRay (1/2) d) + A (ttRay 0 d)

theorem secondTensor_read (d : ChartState) (b : Band) (k : Fin 2) :
    modalRead (secondTensor A d) b k =
      modalRead (A d) b k - 2*modalRead (A (ttRay (1/2) d)) b k +
        modalRead (A (ttRay 0 d)) b k := by
  simp only [modalRead,secondTensor,pair_add,pair_sub,map_add,map_sub]
  ring

theorem dyadic_modal (h : ∀ i j, TaylorJet s a (fun d => A d i j)) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ b k t, 0 < t → t ≤ 1 →
      |modalRead (A (ttRay t d)) b k -
        2 * modalRead (A (ttRay (t/2) d)) b k + modalRead (A (ttRay 0 d)) b k| ≤
       (B * radiusTT d ^ 10 / bandFreq b ^ (2*n)) * t^((5:ℝ)/4) := by
  have H (i j : I) : JetBound s a 10 (fun d => secondTensor A d i j) := (h i j).defect
  obtain ⟨B,hB,hF⟩ := uniform_modal (A:=secondTensor A) H n
  refine ⟨B,hB,fun d hd b k t ht ht' => ?_⟩
  have e := hF _ (ttRay_mem ⟨ht.le,ht'⟩ hd) b k
  rw [secondTensor_read,ttRay_mul,ttRay_mul,zero_mul,show 1/2*t=t/2 by ring] at e
  refine e.trans_eq ?_
  rw [radiusTT_ten,radiusTT_ten,size_scale ht.le,Real.mul_rpow ht.le (sizeTT_nonneg d)]
  ring

theorem modal_remainder (h : ∀ i j, TaylorJet s a (fun d => A d i j)) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ b k l,
      HasDerivAt (fun t => modalRead (A (ttRay t d)) b k) l 0 →
      modalRead (A (ttRay 0 d)) b k = 0 →
      |modalRead (A d) b k - l| ≤ B * radiusTT d ^ 10 / bandFreq b ^ (2*n) := by
  obtain ⟨B,hB,he⟩ := dyadic_modal h n
  refine ⟨10*B,by positivity,fun d hd b k l hl hz => ?_⟩
  have hp := bandFreq_pos b
  have h := TorusInterpolation.second_bound _ l
    (B*radiusTT d ^ 10 / bandFreq b ^ (2*n)) hl (by positivity) (he d hd b k)
  rw [ttRay_one,hz,sub_zero] at h
  exact h.trans_eq (by ring)

#print axioms dyadic_modal
#print axioms modal_remainder
end ADM.Quantum.Osgood
