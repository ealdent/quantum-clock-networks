import SliceAdmissibleRipple
import SliceAdmissibleAction
import SliceSignedClosure

/-! # Limiting pairs of jets near an admissible slice -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Pair Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  {U : Set Surface} {h : ℝ} {A : Surface}

/-- Joint access only in the limit of the second spatial site. -/
def Reach (U : Set Surface) (z : Jet) : Prop :=
  ∀ᶠ L in 𝓝 ((z.2,z.2) : J × J), ∃ T : ℕ → Surface,
    (∀ k, T k ∈ U ∧ SlopeSeparated 0 (Ripple.next 0 k) ∧ jet (T k) 0 = (z.1,L.1)) ∧
    Tendsto (fun k => jet (T k) (Ripple.next 0 k)) atTop (𝓝 (z.1,L.2))

def PairAt (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) : Prop :=
  ∀ A ∈ U, ∀ y : X, SlopeSeparated 0 y → ∀ μ ν : V →L[ℝ] ℝ,
    Commute (D.avg (N F μ (jet A 0))) (D.avg (N F ν (jet A y)))

theorem Reach.access (hr : Reach U z) :
    ∀ᶠ L in 𝓝 z.2, ∃ T ∈ U, jet T 0 = (z.1,L) := by
  have he : Tendsto (fun L : J => (L,L)) (𝓝 z.2) (𝓝 (z.2,z.2)) :=
    tendsto_id.prodMk_nhds tendsto_id
  filter_upwards [he.eventually hr] with L hl
  obtain ⟨T,hT,_⟩ := hl
  exact ⟨T 0,(hT 0).1,(hT 0).2.2⟩

theorem Reach.commute (hr : Reach U z) (H : SmoothFamily F)
    (hz : z ∈ Multi.common F) (hp : PairAt U F D) :
    ∀ᶠ L in 𝓝 ((z.2,z.2) : J × J), ∀ μ ν : V →L[ℝ] ℝ,
      Commute (D.avg (N F μ (z.1,L.1))) (D.avg (N F ν (z.1,L.2))) := by
  have he : Tendsto (fun L : J × J => (z.1,L.2))
      (𝓝 (z.2,z.2)) (𝓝 z) := by
    simpa using (show Continuous (fun L : J × J => (z.1,L.2)) by fun_prop).tendsto (z.2,z.2)
  filter_upwards [hr,he.eventually (H.open_common.eventually_mem hz)] with L hl hL μ ν
  obtain ⟨T,hT,ht⟩ := hl
  let M := D.avg (N F μ (z.1,L.1))
  have hs := (D.avg.continuous.continuousAt.tendsto.comp
    ((H.fderiv_N ν hL).continuousAt.tendsto.comp ht))
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x:=M) |>.mul hs)
    (hs.mul (tendsto_const_nhds (x:=M))) (Eventually.of_forall fun k => by
      have hk := hp (T k) (hT k).1 _ (hT k).2.1 μ ν
      rw [(hT k).2.2] at hk
      exact hk.eq)
#print axioms Reach.access
#print axioms Reach.commute

end LocalAction

end ADM.Slice
