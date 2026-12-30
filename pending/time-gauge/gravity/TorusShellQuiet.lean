import TorusShellTolerance

/-! # Quantitative control outside the prepared section -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def noisy (R : ℝ) (i : Site) : Set Labels :=
  outside (.inr (i,true)) (R * aperture b ρ (.inr (i,true))) ∪
  outside (.inr (i,false)) (R * aperture b ρ (.inr (i,false)))

theorem noisy_bound (t : Packet.Tile) {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {i : Site} (hi : i ∉ t.sectionSet) :
    (sample (t.packet h) h).real (noisy b ρ R i) ≤
      2 * leakage b h ((R/2)^2) i := by
  have he (d : Bool) :
      (sample (t.packet h) h).real (outside (.inr (i,d)) (R * aperture b ρ (.inr (i,d)))) =
      leakage b h ((R/2)^2) i := by
    rw [(spare t hi d h).tail (t.unit hh) hh (mul_nonneg hR (aperture_pos b ρ _).le),
      leakage,aperture]
    congr 2
    ring
  exact (measureReal_union_le _ _).trans_eq (by rw [he,he,two_mul])

theorem quiet {z : Labels} {R : ℝ} {i : Site} (hz : z ∉ noisy b ρ R i) :
    sqLength ((rawQ b ρ 1 z).2 i) ≤ R^2 ∧ sqLength ((rawP b ρ 1 z).2 i) ≤ R^2 := by
  have hs (d : Bool) : ‖z (.inr (i,d)) - (0:Labels) (.inr (i,d))‖ ≤
      R * aperture b ρ (.inr (i,d)) := by
    rw [Pi.zero_apply,sub_zero]
    apply le_of_not_gt
    cases d
    · exact fun h => hz (Or.inr h)
    exact fun h => hz (Or.inl h)
  have hq : (rawQ b ρ 1 0).2 i = 0 := by funext k; simp [rawQ,sumLabel,diffLabel]
  have hp : (rawP b ρ 1 0).2 i = 0 := by funext k; simp [rawP,sumLabel,diffLabel]
  simpa only [hq,hp,sub_zero] using standing_error b ρ hs

theorem close_tail {R : ℝ} (hR : 0 ≤ R) {u q : Slots} {i : Site} (v : Point)
    (hu : sqLength (u.2 i) ≤ (R/2)^2) (hq : sqLength (q.2 i) ≤ (R/2)^2) :
    sqLength (u.2 i - moved v i q) ≤ R^2 := by
  have ht : sqLength (-moved v i q) ≤ (R/2)^2 := by
    rw [show sqLength (-moved v i q) = sqLength (moved v i q) by simp [sqLength],
      moved,spin_length]
    exact hq
  simpa only [add_halves] using sqLength_bound (u:=u.2 i - moved v i q) (div_nonneg hR zero_le_two)
    (div_nonneg hR zero_le_two) ht (by simpa only [sub_neg_eq_add,sub_add_cancel] using hu)

theorem cover {R : ℝ} (hR : 0 ≤ R) {q p : Slots} (T : Finset Site)
    (hsmall : ∀ i ∉ S, sqLength (q.2 i) ≤ (R/2)^2 ∧ sqLength (p.2 i) ≤ (R/2)^2) :
    (orbitTest b ρ T R q p)ᶜ ⊆
      (orbitTest b ρ S R q p)ᶜ ∪ ⋃ i ∈ T \ S, noisy b ρ (R/2) i := by
  intro z hz
  by_contra he
  obtain ⟨h1,h2⟩ := not_or.mp he
  obtain ⟨v,hu,hv⟩ := notMem_compl_iff.mp h1
  apply hz
  refine ⟨v,⟨hu.1,?_⟩,⟨hv.1,?_⟩⟩
  · intro i hi
    by_cases hs : i ∈ S
    · exact hu.2 i hs
    have hm : z ∉ noisy b ρ (R/2) i :=
      fun h => h2 (mem_biUnion (Finset.mem_sdiff.mpr ⟨hi,hs⟩) h)
    exact close_tail hR v (quiet b ρ hm).1 (hsmall i hs).1
  intro i hi
  by_cases hs : i ∈ S
  · exact hv.2 i hs
  have hm : z ∉ noisy b ρ (R/2) i :=
    fun h => h2 (mem_biUnion (Finset.mem_sdiff.mpr ⟨hi,hs⟩) h)
  exact close_tail hR v (quiet b ρ hm).2 (hsmall i hs).2

/-- Simultaneous confinement on the active section suffices. The error
outside it is controlled without dividing by the projection probability. -/
theorem transfer (t : Packet.Tile) {h R η : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {q p : Slots} (T : Finset Site)
    (hsmall : ∀ i ∉ t.sectionSet, sqLength (q.2 i) ≤ (R/2)^2 ∧ sqLength (p.2 i) ≤ (R/2)^2)
    (hc : (sample (t.packet h) h).real (orbitTest b ρ t.sectionSet R q p)ᶜ ≤ η) :
    (sample (t.packet h) h).real (orbitTest b ρ T R q p)ᶜ ≤
      η + 2 * total b h (((R/2)/2)^2) T := by
  refine (measureReal_mono (cover b ρ hR T hsmall)).trans
    ((measureReal_union_le _ _).trans (add_le_add hc ?_))
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [total,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi =>
    noisy_bound b ρ t hh (div_nonneg hR zero_le_two) (Finset.mem_sdiff.mp hi).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg zero_le_two (Real.exp_pos _).le))

#print axioms transfer

end ADM.Quantum.AntiWick.Infinite.Shell
