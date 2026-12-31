import SliceLocalTiltEqual

/-! # Necessary and sufficient conditions for the three centered tests

The common smooth domain and pointwise action laws remain hypotheses.
No extension from centered tests to the full bracket is claimed here.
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
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

/-- If the normals happen to coincide at a metric contrast, the derivative
condition still holds there by continuity through nearby tilted jets. -/
theorem tilt_zero_contrast (hz : z ∈ Multi.common F)
    (hd : (F false).g z.1 ≠ (F true).g z.1 ∨ (F false).n z ≠ (F true).n z)
    (hh : h ≠ 0) (hsa : ∀ w ∈ Multi.common F, ∀ v u : E, ⟪Q w v,u⟫_ℂ = ⟪v,Q w u⟫_ℂ)
    (hexact : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
      Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L)
    (i : Bool) (l : Cov) (v : E) : velocity Q (F i) z l v = 0 := by
  obtain ⟨_,_,ha,_⟩ := hexact 0
  have hc : ContinuousAt (fun w => tilt (F i) w l) z :=
    continuousAt_const.prodMk_nhds
      ((contDiffAt_const (c:=l)).smulRight ((F i).smoothAt (hz i))).continuousAt
  have ht : ContinuousAt (fun w => velocity Q (F i) w l v) z :=
    ((ha.smooth_weight hz hd hh v).fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply hc
  by_contra hn
  have hv : ∀ᶠ M in 𝓝 z.2, velocity Q (F i) (z.1,M) l v ≠ 0 :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      (ht.eventually (eventually_ne_nhds hn))
  obtain ⟨M,⟨hM,k,hk⟩,hn'⟩ := ((near_response hz hd).and_eventually hv).exists
  have hd' : (F false).n (z.1,M) ≠ (F true).n (z.1,M) := by
    intro hne
    exact transverse (hM false) (hM true) hk (by rw [hne,sub_self,map_zero])
  exact hn' (tilt_zero hM hd' hh hsa hexact i l v)

/-- At a contrast of normals it is enough to impose the two projected
derivative and idempotence conditions. At coincident normals no further
condition is needed for the individual centered test. -/
theorem Acts.exact_of_tilt (ha : Acts F i₀ h Q B k K L) (hh : h ≠ 0)
    (hp : ∀ w ∈ Multi.common F, (F false).n w ≠ (F true).n w →
      Q w * Q w = Q w ∧ ∀ i : Bool, ∀ v : E, velocity Q (F i) w (coord k) v = 0) :
    Exact F i₀ h Q k K L := by
  intro R hg m v Φ
  by_cases hn : (F false).n (jet R 0) = (F true).n (jet R 0)
  · exact ha.same_exact hg hh hn m v
  have hc := hp _ (hg.mem (x:=0) (by simp [site])) hn
  have hd := ha.tilt_defect hg hh hn hc.1 m v
  dsimp only at hd
  rw [tilted,hc.2,hc.2,map_zero,map_zero,add_zero,smul_zero,smul_zero,sub_eq_zero] at hd
  exact hd

/-- On the stated domain the centered coordinate tests are equivalent
to pointwise idempotence and first-order invariance under both normal tilts
wherever the oriented normals differ. -/
theorem exact_iff (hh : h ≠ 0)
    (hsa : ∀ w ∈ Multi.common F, ∀ v u : E, ⟪Q w v,u⟫_ℂ = ⟪v,Q w u⟫_ℂ)
    {J M : Fin 3 → Module.End ℂ (Dom F i₀ E)}
    (ha : ∀ k, Acts F i₀ h Q B k (J k) (M k)) :
    (∀ k, Exact F i₀ h Q k (J k) (M k)) ↔
    (∀ z ∈ Multi.common F, (F false).n z ≠ (F true).n z →
      Q z * Q z = Q z ∧ ∀ i : Bool, ∀ l : Cov, ∀ v : E, velocity Q (F i) z l v = 0) := by
  constructor
  · intro he w hw hn
    have hx : ∀ k : Fin 3, ∃ K L : Module.End ℂ (Dom F i₀ E),
        Acts F i₀ h Q B k K L ∧ Exact F i₀ h Q k K L :=
      fun k => ⟨J k,M k,ha k,he k⟩
    exact ⟨projective_auto hw (.inr hn) hh hx,tilt_zero hw hn hh hsa hx⟩
  · intro hp k
    exact (ha k).exact_of_tilt hh fun w hw hn =>
      ⟨(hp w hw hn).1,fun i => (hp w hw hn).2 i (coord k)⟩

#print axioms tilt_zero_contrast
#print axioms Acts.exact_of_tilt
#print axioms exact_iff
end ADM.Slice.Local.Slope
