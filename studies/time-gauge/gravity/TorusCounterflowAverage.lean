import TorusCounterflowLocalized
import TorusShortPair

/-! # All bounded continuous invariant measurements on the coherent superposition -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open TorusAtlas.Clip.Short (mix mix_H mix_factor detect)

def pair (r : ℝ) (z : ℂ) (h : ℝ) := balanced (launch r true h) (launch r false h) z

theorem unit (r h : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖pair r z h‖ = 1 :=
  balanced_unit (ket_unit _ (zero (level r h) true)) (ket_unit _ (zero (level r h) false))
    (orthogonal _) hz

theorem average (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = 1) (F : Sector.Test) :
    Tendsto (F.eval (pair r z)) (𝓝[>] (0:ℝ))
      (𝓝 ((F.f (target r true) + F.f (target r false))/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := show 0 < ε/3 by positivity
  have hl := fun b => (localized hr b).limit F.f F.cont.measurable F.bounded.choose_spec
    F.inv F.cont.continuousAt
  filter_upwards [(hl true).eventually (gt_mem_nhds hd),
    (hl false).eventually (gt_mem_nhds hd)] with h ha hb
  have he := mix_H (norm_one (α := ℂ)) hz ha.le hb.le
  rw [mix_factor,one_smul,one_mul,one_mul] at he
  let A := mix (launch r true h) (launch r false h) (F.f (target r true))
    (z * F.f (target r false))
  have hm := norm_inner_le_norm (𝕜:=ℂ) (pair r z h)
    (observable F.f F.cont.measurable F.bounded.choose_spec F.inv h (pair r z h) - A)
  have hi : ⟪pair r z h,A⟫_ℂ =
      ((((F.f (target r true) + F.f (target r false))/2):ℝ):ℂ) := by
    dsimp only [A,pair,launch,packet]
    rw [detect (ket_unit _ (zero (level r h) true))
      (ket_unit _ (zero (level r h) false)) (orthogonal _),← mul_assoc,
      Complex.conj_mul',hz]
    push_cast
    ring
  rw [inner_sub_right,hi,← husimi_eq,← Complex.ofReal_sub,Complex.norm_real,unit _ _ hz,
    one_mul] at hm
  rw [dist_eq_norm]
  exact hm.trans_lt (he.trans_lt (by linarith))

theorem supported (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = 1) :
    Supported {target r true,target r false} (pair r z) := by
  refine ⟨fun h _ => unit r h hz,fun F m hF t ht => (average hr hz F).eventually
    (gt_mem_nhds ?_)⟩
  linarith [hF _ (show target r true ∈ ({target r true,target r false}:Set Labels) by simp),
    hF _ (show target r false ∈ ({target r true,target r false}:Set Labels) by simp)]

#print axioms unit
#print axioms average
#print axioms supported

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
