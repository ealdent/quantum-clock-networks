import SliceConfidenceMeter
import SliceConfidenceBase
import SliceGauss

/-! # One shear POVM, one positive-energy state and a uniform confidence guarantee -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy Shift Cell Resolve
open MeasureTheory
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas)
variable {α δ t s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
open Mesh GroupLaw
variable {d e : ℝ}
variable (q : Launch u a j p T ε γ)

def meter (g : Grid T δ) : Detector (Fin g.n) Space :=
  sensor g.value (g.tag q) (g.tag_measurable q)

theorem meter_of_packet (g : Grid T δ)
    (hd : δ ≤ T/4) {x : Space} (hx : ‖x‖ = 1)
    (hs : ∀ t : ℝ, ∃ ξ : H, Supported (Icc (t-δ) (t+δ)) ξ ∧
      ‖embed (Hardy.flow t x) - ξ‖ ≤ α) :
    Accurate (meter q g) x T (2*δ) (α^2) := by
  intro t ht
  obtain ⟨ξ,hξ,he⟩ := hs t
  exact sensor_good g.value (g.tag_measurable q) (flow_unit hx t) hξ
    (fun _ hr => g.accurate q ht hd hr) he

theorem prepare (g : Grid T (d/2)) (hd : 0 < d) (hT : d ≤ T/2)
    (hp : 0 < α) (he : 0 < e) (he' : e ≤ 1) :
    ∃ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re = α + 2*Real.log (4/e)/d ∧
      ‖energy Hardy.flow x‖ ≤ α + 4*Real.log (4/e)/d ∧
      (∀ t : ℝ, Supported (Icc α (α + 4*Real.log (4/e)/d))
        (Gowdy.Weyl.fourier (embed (Hardy.flow t x.val)))) ∧
      Accurate (meter q g) x.val T d e := by
  obtain ⟨x,ξ,hx,_,hm,hb,hs⟩ := gauss_confidence hp he he' (half_pos hd)
  rw [show Real.log (4/e)/(d/2) = 2*Real.log (4/e)/d by ring] at hm
  have hbw : 2*Real.log (4/e)/(d/2) = 4*Real.log (4/e)/d := by ring
  rw [hbw] at hb
  refine ⟨x,hx,hm,hb,fun t => by rw [← hbw]; exact (hs t).1,?_⟩
  have h := meter_of_packet (α := Real.sqrt e) q g (by linarith) hx
    (fun t => ⟨U t ξ,(hs t).2.1,(hs t).2.2.1⟩)
  rwa [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),Real.sq_sqrt he.le] at h

#print axioms meter_of_packet
#print axioms prepare

end Confidence

end ADM.Slice
