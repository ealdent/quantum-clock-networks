import SliceLocalSlopeFreeze

/-! # Projectivity required by the actual bracket with variable jet weights

The domain is the common smooth test domain at one marked point. Only the
unit lapse and three positive pulses are used. No positivity or commutation
is imposed on the operator coefficients.
-/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}

variable {z : Jet}

/-- Exactness forces idempotence at a metric contrast. It suffices that
the weight be norm continuous locally on the single fixed-event fiber. -/
theorem projective_fiber (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) (hh : h ≠ 0)
    (hQ : ∀ᶠ M in 𝓝 z.2, ContinuousAt (fun N : J => Q (z.1,N)) M)
    (hexact : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
      Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L) :
    Q z * Q z = Q z := by
  by_contra hn
  have hu : Q z - Q z * Q z ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  obtain ⟨v,ht⟩ := blind_frozen (P:=Q) i₀ hh hz hd hQ.self_of_nhds hu
  obtain ⟨M,⟨hM,k,m,hm,hbad⟩,hc⟩ := (ht.and_eventually hQ).exists
  obtain ⟨K,W,ha,he⟩ := hexact k
  let A := inclined (z.1,M)
  have hA : Good (Multi.chart F i₀) site A := inclined_good (f:=Multi.chart F i₀) hM
  have hj : jet A 0 = (z.1,M) := inclined_origin _
  have hmA : m ((F false).n (jet A 0)) = m ((F true).n (jet A 0)) := by rw [hj]; exact hm
  have hq : ContinuousAt (fun N : J => Q (A 0,N) v) (jet A 0).2 := by
    rw [hj,show A 0 = z.1 from congrArg Prod.fst hj]
    exact hc.clm_apply continuousAt_const
  have hf := ha.freeze_vector hA hmA v hq
  have heq := he A hA m v
  dsimp only at hf heq
  rw [hf,hj] at heq
  apply hbad
  rw [Multi.anomaly,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply]
  exact sub_eq_zero.mpr heq

/-- The common open domain may contain either time orientation. Self-adjoint
effects satisfying the conclusion are orthogonal projections. -/
theorem projective (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1) (hh : h ≠ 0)
    (hQ : ContinuousOn Q (Multi.common F))
    (hexact : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
      Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L) :
    Q z * Q z = Q z := by
  refine projective_fiber hz hd hh ?_ hexact
  have hj : Continuous (fun M : J => (z.1,M)) := continuous_const.prodMk continuous_id
  filter_upwards [hj.continuousAt.eventually ((Multi.common_open F).eventually_mem hz)] with M hM
  exact (hQ.continuousAt ((Multi.common_open F).mem_nhds hM)).comp hj.continuousAt

#print axioms projective_fiber
#print axioms projective
end ADM.Slice.Local.Slope
