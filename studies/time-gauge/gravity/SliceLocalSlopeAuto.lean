import SliceLocalSlopeAutoSmooth

/-! # Exact closure forces idempotence without a regularity postulate -/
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
open Sample.Binary (unsharp_vector response_coord metric_of_response normal_of_response)
variable {z : Jet}

/-- A common event at which the frames differ in metric or in choice of
normal can be tested with arbitrarily small changes of slope. -/
theorem near_response (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z) :
    ∃ᶠ M in 𝓝 z.2, (z.1,M) ∈ Multi.common F ∧
      ∃ k : Fin 3, response (F false) (F true) (z.1,M) (coord k) ≠ 0 := by
  intro ht
  have hu : ∀ᶠ M in 𝓝 z.2, (z.1,M) ∈ Multi.common F :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      ((Multi.common_open F).eventually_mem hz)
  have he : ∀ᶠ M in 𝓝 z.2, ∀ l, response (F false) (F true) (z.1,M) l = 0 := by
    filter_upwards [ht,hu] with M hn hM
    apply response_coord
    exact fun i => by_contra fun h => hn ⟨hM,i,h⟩
  exact hd.elim (· (metric_of_response (hz false) (hz true) he))
    (· (normal_of_response (hz false) (hz true) he))

/-- No continuity, positivity, boundedness uniform in the jet, or
completeness of the fiber is required. All operators act on the common
smooth test domain, and the coordinate tests see only the bracket values
at good surfaces. -/
theorem projective_auto (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0)
    (hexact : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
      Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L) :
    Q z * Q z = Q z := by
  by_contra hn
  obtain ⟨v,hv⟩ := unsharp_vector (Q z) (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨_,_,hu,_⟩ := hexact 0
  have ht : ∀ᶠ M in 𝓝 z.2, (Q (z.1,M) - Q (z.1,M) * Q (z.1,M)) v ≠ 0 :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      ((hu.smooth_defect hz hd hh v).continuousAt.eventually (eventually_ne_nhds hv))
  obtain ⟨M,⟨hM,k,hk⟩,hψ⟩ := ((near_response hz hd).and_eventually ht).exists
  obtain ⟨m,hm,hk'⟩ := blind_at (hM false) (hM true) hk
  have hd' : (F false).n (z.1,M) ≠ (F true).n (z.1,M) := by
    intro hne
    exact transverse (hM false) (hM true) hk (by rw [hne,sub_self,map_zero])
  obtain ⟨K,W,ha,he⟩ := hexact k
  let A := inclined (z.1,M)
  have hA : Good (Multi.chart F i₀) site A := inclined_good (f:=Multi.chart F i₀) hM
  have hj : jet A 0 = (z.1,M) := inclined_origin _
  have hmA : m ((F false).n (jet A 0)) = m ((F true).n (jet A 0)) := by rw [hj]; exact hm
  have hq : ContinuousAt (fun N : J => Q (A 0,N) v) (jet A 0).2 := by
    rw [hj,show A 0 = z.1 from congrArg Prod.fst hj]
    exact (ha.smooth_weight hM (.inr hd') hh v).continuousAt.comp
      (f:=fun N : J => (z.1,N)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have hf := ha.freeze_vector hA hmA v hq
  have heq := he A hA m v
  dsimp only at hf heq
  rw [hf,hj] at heq
  have ht' := Multi.anomaly_probe F i₀ h (Q (z.1,M)) hA (x:=0) (by simp [site])
    (regular_pulse site (k,false)) m v
  rw [Multi.anomaly,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,
    pulse_slope,hj] at ht'
  have hez := (sub_eq_zero.mpr heq).symm.trans ht'
  exact neg_ne_zero.mpr (smul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr hk') hψ)) hez.symm

#print axioms near_response
#print axioms projective_auto
end ADM.Slice.Local.Slope
