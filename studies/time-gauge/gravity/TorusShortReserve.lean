import TorusShortLower

/-! # A finite set of occupation means controls the launch residual uniformly over all states -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open AntiWick.Infinite.Occupation
open AntiWick.Infinite.Packet (Controls scaled_measurable scaled_invariant scaled_bound)
open AntiWick.Infinite.Ray (miss miss_measurable miss_bound invariant_miss miss_nonneg deviation)
variable {A : Family} {L : ℝ}

theorem box_test {U : Set Labels} (hu : U ∈ 𝓝 (0:Labels)) {η : ℝ} (he : 0 < η) :
    ∃ (R : Finset AllMode) (b : ℝ), 0 < b ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x : ↥neutral, ‖x‖ = 1 → (∀ i ∈ R, ModeBound x.val i (b/h)) → Controls U h η x := by
  obtain ⟨R,r,hr,hbox⟩ := box_inside hu
  have lim : Tendsto (fun b : ℝ => ∑ i ∈ R, (b+b)/(r i)^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using tendsto_finset_sum R (fun i _ => (hi.add hi).div_const ((r i)^2))
  obtain ⟨b,hb,hc⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and (lim.eventually (gt_mem_nhds he))).exists
  change 0 < b at hb
  refine ⟨R,b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with h hh ht x hx hM
  have hg := controls (N:=fun _ => b/h) hx hh (fun i _ => hr i) hbox hM
  apply hg.mono Subset.rfl
  refine le_trans ?_ (le_of_lt hc)
  apply Finset.sum_le_sum
  intro i _
  rw [mul_div_cancel₀ _ (show h ≠ 0 from ne_of_gt hh)]
  exact div_le_div_of_nonneg_right (add_le_add (le_of_lt ht) le_rfl) (sq_nonneg _)

theorem required (hc : Center A s 0 L) {ε : ℝ} (he : 0 < ε) :
    ∃ (R : Finset AllMode) (b : ℝ), 0 < b ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x : ↥neutral, ‖x‖ = 1 → (∀ i ∈ R, ModeBound x.val i (b/h)) →
        ‖(A h).H s x - (L:ℂ) • x‖ < ε := by
  obtain ⟨f,hf,C,hb,hi,hl,ho⟩ := hc
  obtain ⟨U,hU,hg⟩ := hl _ (half_pos he)
  let η := (ε^2 - (ε/2)^2) / ((C+|L|)^2+1)
  have ht : 0 < ε^2 - (ε/2)^2 := by nlinarith [sq_pos_of_pos he]
  have hη : 0 < η := div_pos ht (by positivity)
  have hη' : ((C+|L|)^2+1) * η = ε^2 - (ε/2)^2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨R,b,hb',hm⟩ := box_test hU hη
  refine ⟨R,b,hb',?_⟩
  filter_upwards [self_mem_nhdsWithin,hm,hg] with h hh hm' hg' x hx hM
  have hf' := scaled_measurable (hf h) h
  have hi' := scaled_invariant (hi h) h
  have ho' := hm' x hx hM _ (miss_measurable (ε/2) L hf') (miss_bound _ _ _)
    (invariant_miss _ _ _ hi') (miss_nonneg _ _ _) (fun y hy => if_neg (not_le.mpr (hg' _ hy)))
  have hs := deviation _ hf' (scaled_bound (hb h) h) hi' L (ε/2) x hx
  rw [ho _ hh]
  refine lt_of_pow_lt_pow_left₀ 2 he.le (hs.trans_lt ?_)
  apply add_lt_of_lt_sub_left
  exact (mul_le_mul_of_nonneg_left ho' (sq_nonneg _)).trans_lt (by linarith)

#print axioms box_test
#print axioms required

end ADM.Quantum.TorusAtlas.Clip.Short
