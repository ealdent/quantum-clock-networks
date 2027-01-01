import TorusClipProfilesScale

/-! # Local reductions of products and finite families of profile blocks -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Filter Set
open LatticeCharge (Site idx)
open TorusModuli (Input)
open LatticeAtlas (envelope envelope_pos)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace ProfileReduction

theorem ident : ProfileReduction (id : E → E) := by
  refine ⟨0,le_rfl,fun x =>
    ⟨ContinuousLinearMap.id ℝ E,-x,ContinuousLinearMap.norm_id_le,?_,?_⟩⟩
  · simp
  · exact Eventually.of_forall fun _ => rfl

private theorem contractive {L : E →L[ℝ] E} (h : ‖L‖ ≤ 1) (y : E) : ‖L y‖ ≤ ‖y‖ := by
  simpa only [one_mul] using L.le_of_opNorm_le h y

theorem prod {f : E → E} {g : G → G} (hf : ProfileReduction f) (hg : ProfileReduction g) :
    ProfileReduction (Prod.map f g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,_,hg⟩ := hg
  refine ⟨max C D,hC.trans (le_max_left _ _),fun x => ?_⟩
  obtain ⟨L,c,hl,hx,he⟩ := hf x.1
  obtain ⟨M,d,hm,hy,hk⟩ := hg x.2
  refine ⟨L.prodMap M,(c,d),?_,?_,?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul,Prod.norm_def]
    exact max_le ((contractive hl y.1).trans (norm_fst_le y))
      ((contractive hm y.2).trans (norm_snd_le y))
  · rw [Prod.norm_def]
    exact max_le_max hx hy
  · filter_upwards [continuousAt_fst.eventually he,continuousAt_snd.eventually hk] with y h₁ h₂
    exact Prod.ext h₁ h₂

theorem pi {ι : Type} [Fintype ι] {f : ι → E → E} (hf : ∀ i, ProfileReduction (f i)) :
    ProfileReduction (fun x : ι → E => fun i => f i (x i)) := by
  unfold ProfileReduction at hf
  choose R _ hR using hf
  obtain ⟨C,hC⟩ := Finite.bddAbove_range R
  refine ⟨max 0 C,le_max_left _ _,fun x => ?_⟩
  choose L c hL hB he using fun i => hR i (x i)
  let M : (ι → E) →L[ℝ] (ι → E) :=
    ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i)
  refine ⟨M,c,?_,?_,?_⟩
  · refine M.opNorm_le_bound zero_le_one fun y => ?_
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (contractive (hL i) (y i)).trans (norm_le_pi_norm y i)
  · exact (pi_norm_le_iff_of_nonneg (le_max_left 0 C)).mpr fun i =>
      (hB i).trans ((hC (mem_range_self i)).trans (le_max_right _ _))
  · have h : ∀ᶠ y in 𝓝 x, ∀ i, f i (L i (y i) + c i) = f i (y i) + c i :=
      eventually_all.mpr fun i => (continuousAt_apply i x).eventually (he i)
    exact h.mono fun _ hy => funext hy

#print axioms prod
#print axioms pi

end ProfileReduction

end ADM.Quantum.TorusAtlas.Clip
