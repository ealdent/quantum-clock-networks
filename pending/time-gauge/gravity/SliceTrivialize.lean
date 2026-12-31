import SliceTrivializeGauge

/-! # Local event tests without differentiability of the choice of coordinates -/
noncomputable section
namespace ADM.Slice.Trivialize
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily Along)
open Endpoint.TwoSite (FitsAt Fits Pulses periodic probe)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {h : ℝ}
  {x y : X} {P Q : X → ℝ} {l : Cov} {B : Surface → Op E} {k : ℂ}

variable {T : Transport E}

namespace Transport

/-- Compare operators in different fibers by bringing the second to the first. -/
def across (T : Transport E) (A G : Surface) (L : Op E) : Op E :=
  (T.move A G).toLinearIsometry.toContinuousLinearMap.comp
    (L.comp (T.move G A).toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace E] in
theorem back_across (T : Transport E) (A G : Surface) (L : Op E) :
    T.back A (T.across A G L) = T.back G L := by
  ext v
  change T.move 0 A (T.move A G (L (T.move G A (T.move A 0 v)))) = _
  rw [T.cocycle,T.cocycle,back_apply]

theorem event_cross_iff (hc : T.Coherent U M) (ha : A ∈ U) (hg : G ∈ U)
    (x y : X) (p q : C(Ω,ℝ)) :
    Commute ((T.event U M (A x)).avg p) ((T.event U M (G y)).avg q) ↔
      Commute ((M A x).avg p) (T.across A G ((M G y).avg q)) := by
  rw [event_eq hc ha,event_eq hc hg,← T.back_across A G]
  unfold Commute SemiconjBy
  rw [← T.back_mul,← T.back_mul,(T.back_injective A).eq_iff]

end Transport

/-- Inputs for the local classification and separated-site results. Neither
the unitary transport nor the event meter must be continuous. The only
regularity assumption here concerns norms at zeros of domain sections. -/
theorem inputs (hc : T.Coherent U M) (rp : Paired T U F M h)
    (r : Marks T U F M h) (hd : r.Diagonal)
    (hz : ∀ x, ZeroRegular U (r.domain x 0)) :
    Events.Paired U F (T.event U M) h ∧ (r.fixed hc).Exact ∧ (r.fixed hc).Weak :=
  ⟨rp.fixed hc,(r.diagonal_iff_exact hc).mp hd,r.fixed_weak hc hz⟩

/-- Starting from given event actions, every choice of fiber coordinates
has a realization. The original weak condition suffices in this direction. -/
theorem gauge_inputs (T : Transport E) {D : V → Readout Ω E}
    (rp : Events.Paired U F D h) (r : Events.Marks U F D h)
    (he : r.Exact) (hw : r.Weak) :
    T.Coherent U (T.mount D) ∧ Paired T U F (T.mount D) h ∧
    (T.mount_marks r).Diagonal ∧
    ((T.mount_marks r).fixed (T.mount_coherent U D)).Weak :=
  ⟨T.mount_coherent U D,T.mount_paired rp,(T.mount_diagonal_iff r).mpr he,
    (T.mount_weak_iff r).mpr hw⟩

#print axioms Transport.event_cross_iff
#print axioms inputs
#print axioms gauge_inputs
end ADM.Slice.Trivialize
