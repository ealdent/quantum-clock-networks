import GowdyVolumeUVCdf

/-! # Recovering a residual translation from sharp volume thresholds

Two limiting readings exclude escape in either direction. Compactness then
gives a cluster point for the shifts, and the translated distribution of a
nonzero state determines that point uniquely, even on a dense set of probes.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVRigid
open History Filter Set VolumeUVCdf
open ArealFree (W)
open scoped Topology
set_option maxHeartbeats 650000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} {l : Filter ι} {x : ι → Kin E} {y : Kin E}
variable {d : ι → ℝ} {r s : ℝ} {M : ℝ → ℝ} {S : Set ℝ}

theorem cdf_fixed (hx : Tendsto x l (𝓝 y)) (c : ℝ) :
    Tendsto (fun i => cdf (x i) c) l (𝓝 (cdf y c)) :=
  cdf_tendsto hx (c := fun _ => c) tendsto_const_nhds

omit [CompleteSpace E] in
theorem shift_tendsto (hx : Tendsto x l (𝓝 y)) (hd : Tendsto d l (𝓝 r)) :
    Tendsto (fun i => W 0 (d i) (x i)) l (𝓝 (W 0 r y)) := by
  have hp : Tendsto (fun i => ((0:ℝ),d i,x i)) l (𝓝 (0,r,y)) :=
    tendsto_const_nhds.prodMk_nhds (hd.prodMk_nhds hx)
  have hh := ((ArealFree.W_joint (E := E)).tendsto (0,r,y)).comp hp
  simpa only [Function.comp_def] using hh

theorem cdf_translate (hx : Tendsto x l (𝓝 y)) (hd : Tendsto d l (𝓝 r)) (c : ℝ) :
    Tendsto (fun i => cdf (W 0 (d i) (x i)) c) l (𝓝 (cdf y (c-r))) := by
  simpa only [cdf_shift] using cdf_fixed (shift_tendsto hx hd) c

private theorem no_period (hy : y ≠ 0) {p : ℝ} (hp : 0 < p)
    (h : Function.Periodic (cdf y) p) : False := by
  obtain ⟨c,B,_,hb⟩ := cdf_rise_of_ne_zero hy
  obtain ⟨n,hn⟩ := exists_nat_gt (B/p)
  have hu := cdf_mono y (add_le_add_left ((div_lt_iff₀ hp).mp hn).le c)
  exact hb.not_ge (hu.trans_eq (h.nat_mul n c))

theorem cdf_injective (hy : y ≠ 0) (he : ∀ c, cdf y (c-r) = cdf y (c-s)) : r = s := by
  have hp : Function.Periodic (cdf y) (r-s) := by
    intro c
    rw [← add_sub_assoc, ← he, add_sub_cancel_right]
  rcases lt_trichotomy r s with h | h | h
  · exact (no_period hy (neg_pos.mpr (sub_neg.mpr h)) hp.neg).elim
  · exact h
  · exact (no_period hy (sub_pos.mpr h) hp).elim

private theorem cdf_cont (y : Kin E) (r : ℝ) : Continuous (fun c => cdf y (c-r)) := by
  have hc : Continuous (fun c : ℝ => (y,c-r)) := continuous_const.prodMk (continuous_sub_right r)
  simpa only [Function.comp_def] using (cdf_joint (E := E)).comp hc

theorem cdf_injective_dense (hy : y ≠ 0) (hs : Dense S)
    (he : ∀ c ∈ S, cdf y (c-r) = cdf y (c-s)) : r = s := by
  have h : EqOn (fun c => cdf y (c-r)) (fun c => cdf y (c-s)) S := fun c => he c
  exact cdf_injective hy fun c => h.closure (cdf_cont y r) (cdf_cont y s) (hs c)

/-- Any two limiting probes that rule out the two escape laws give tight shifts. -/
theorem shift_bounded (hx : Tendsto x l (𝓝 y)) {a b A B : ℝ}
    (ha : Tendsto (fun i => cdf (W 0 (d i) (x i)) a) l (𝓝 A))
    (hb : Tendsto (fun i => cdf (W 0 (d i) (x i)) b) l (𝓝 B))
    (hA : A < ‖y‖ ^ 2) (hB : 0 < B) :
    ∃ p q : ℝ, ∀ᶠ i in l, d i ∈ Icc p q := by
  obtain ⟨u,hu⟩ := ((cdf_top y).eventually_const_lt hA).exists
  obtain ⟨v,hv⟩ := ((cdf_bot y).eventually_lt_const hB).exists
  refine ⟨a-u,b-v,?_⟩
  filter_upwards [ha.eventually_lt (cdf_fixed hx u) hu, (cdf_fixed hx v).eventually_lt hb hv]
    with i hi hj
  rw [cdf_shift] at hi hj
  have h₁ := (cdf_mono (x i)).reflect_lt hi
  have h₂ := (cdf_mono (x i)).reflect_lt hj
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- A convergent family of readings on dense thresholds, with neither escape law,
fixes a finite shift and hence all limiting readings. -/
theorem recover_dense [l.NeBot] (hx : Tendsto x l (𝓝 y)) (hy : y ≠ 0)
    (hs : Dense S) (hm : ∀ c ∈ S, Tendsto (fun i => cdf (W 0 (d i) (x i)) c) l (𝓝 (M c)))
    (ha : ∃ a ∈ S, M a < ‖y‖ ^ 2) (hb : ∃ b ∈ S, 0 < M b) :
    ∃ r : ℝ, Tendsto d l (𝓝 r) ∧ ∀ c ∈ S, M c = cdf y (c-r) := by
  obtain ⟨a,ha,hA⟩ := ha
  obtain ⟨b,hb,hB⟩ := hb
  obtain ⟨p,q,hI⟩ := shift_bounded hx (hm a ha) (hm b hb) hA hB
  have key (t : ℝ) (ht : MapClusterPt t l d) (c : ℝ) (hc : c ∈ S) :
      M c = cdf y (c-t) := by
    obtain ⟨u,hu,hd⟩ := mapClusterPt_iff_ultrafilter.mp ht
    exact tendsto_nhds_unique ((hm c hc).mono_left hu)
      (cdf_translate (hx.mono_left hu) hd c)
  have hcomp : IsCompact (Icc p q) := isCompact_Icc
  obtain ⟨r,_,hr⟩ := hcomp.exists_mapClusterPt
    (le_principal_iff.mpr (mem_map.mpr hI) : map d l ≤ 𝓟 (Icc p q))
  refine ⟨r,hcomp.tendsto_nhds_of_unique_mapClusterPt hI ?_,key r hr⟩
  exact fun t _ ht => cdf_injective_dense hy hs fun c hc =>
    (key t ht c hc).symm.trans (key r hr c hc)

#print axioms cdf_fixed
#print axioms shift_tendsto
#print axioms cdf_translate
#print axioms cdf_injective
#print axioms cdf_injective_dense
#print axioms shift_bounded
#print axioms recover_dense
end ADM.Gowdy.VolumeUVRigid
