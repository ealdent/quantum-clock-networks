import SliceFluxStep

/-! # No crossing a chart edge or a coordinate fold between readings -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
structure Charted (c : ℝ) (T : R) : Prop where
  space : Spacelike T
  positive : ∀ z, 0 < eval z (reciprocalScale c T)

variable {c d : ℝ}

/-- The inverse, orientation and pushed density are genuine, and the
    chart and the light cone have not been left. -/
structure Allowed (c : ℝ) (T : R) (s : ℝ) : Prop where
  endPoint : Charted c (stepHeight c T s)
  inverse : DiffJet.Three.Inverse (s • stepV c T) (undo (stepV c T) s)
  orientation : ∀ x, 0 < LinearMap.det (fderiv ℝ (mark (s • stepV c T)) x).toLinearMap
  density : ∀ x f, eval (mark (s • stepV c T) x) (pushSlot (stepV c T) f s) *
      LinearMap.det (fderiv ℝ (mark (s • stepV c T)) x).toLinearMap = eval x f

theorem Charted.near (h : Charted c T) : ∀ᶠ s in 𝓝 0, Allowed c T s := by
  let D := b T (reciprocalScale c T) 1
  have he := (scale_jet (JetVariation.line T D) c).base.positive
    (by simpa only [_root_.zero_smul,add_zero] using h.positive)
  filter_upwards [h.space.line D,he,undo_inverse (stepV c T),pushSlot_exact (stepV c T)]
    with s hs hk hi hl
  exact ⟨⟨hs,hk⟩,hi,fun x => (hl x).2.2.1,fun x => (hl x).2.2.2.2⟩

def Safe (c : ℝ) (T : R) (s : ℝ) := ∀ u ∈ Icc (0:ℝ) s, Allowed c T u

theorem Charted.safe (h : Charted c T) : ∀ᶠ n in atTop, Safe c T (amount n) := by
  obtain ⟨ε,he,hm⟩ := Metric.mem_nhds_iff.mp h.near
  filter_upwards [amount_zero.eventually (gt_mem_nhds he)] with n hn
  intro u hu
  apply hm
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
  exact hu.2.trans_lt hn

theorem Safe.finish {s : ℝ} (h : Safe c T s) (hs : 0 ≤ s) :
    Charted c (stepHeight c T s) :=
  (h s ⟨hs,le_rfl⟩).endPoint
#print axioms Charted.near
#print axioms Charted.safe
#print axioms Safe.finish

end ADM.Slice.GraphFlux.ProperNormal
