import GowdySingleFinite

/-! # A single projective column determines the final area locally

Fix the launch and hold one observation time fixed. The determinant of
its momentum column with the moving column has positive derivative
in the moving observation time, locally around every positive center.
This includes centers where either column entry vanishes. -/

noncomputable section
namespace ADM.Gowdy.LocalSite
open Weyl (Time)
open Single Set Filter
open UV (freq freq_pos excess scaled_det Step excess_nonneg)
open scoped Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2400


theorem column_nonzero (i : ℕ) {x : Pair} (hx : Positive x) :
    (trans i x).b ≠ 0 ∨ (trans i x).d ≠ 0 := by
  have h := scaled_det (freq_pos i) hx.1 hx.2
  rw [← trans_eq i hx] at h
  by_contra! he
  simp [Step.det,he.1,he.2] at h

theorem angular_pos (i : ℕ) {x : Pair} (hx : Positive x) : 0 < U i x x := by
  have hq : 0 < 1 + excess (freq i) x.2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (excess_nonneg _ _)
  rw [U,← sq, mul_comm (trans i x).b, mul_assoc,← sq]
  rcases column_nonzero i hx with h|h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hq (sq_pos_of_ne_zero h))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (mul_nonneg hq.le (sq_nonneg _))

theorem angular_near (i : ℕ) {x : Pair} (hx : Positive x) :
    ∀ᶠ p : Pair × Pair in 𝓝 (x,x), 0 < U i p.1 p.2 := by
  obtain ⟨_,hb,_,hd⟩ := trans_cont i hx
  have hμ : ContinuousAt (fun y : Pair => 1 + excess (freq i) y.2) x := by
    have ht := hx.2
    have hk := freq_pos i
    exact continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_snd.pow 2)) (by dsimp; positivity))
  have hf := continuousAt_fst (p:=(x,x))
  have hg := continuousAt_snd (p:=(x,x))
  have hc : ContinuousAt (fun p : Pair × Pair => U i p.1 p.2) (x,x) :=
    ((hd.comp hf).mul (hd.comp hg)).add (((hb.comp hf).mul (hμ.comp hg)).mul (hb.comp hg))
  exact hc.eventually (lt_mem_nhds (angular_pos i hx))

theorem cross_zero_eq {i : ℕ} {x w : Pair} {S : Set Pair} (hc : Convex ℝ S)
    (hs : ∀ p ∈ S, Positive p ∧ 0 < U i x p) (hx : x ∈ S) (hw : w ∈ S)
    (hfirst : x.1 = w.1) (he : cross i x w = 0) : x.2 = w.2 := by
  let g := fun r => cross i x (line x w r)
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, line x w r ∈ S := fun _ hr =>
    hc.add_smul_sub_mem hx hw hr
  have hd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (freq i * U i x (line x w r) * (w.2-x.2)) r := by
    intro r hr
    obtain ⟨hb,hd⟩ := column_deriv i x w r (hs _ (hmem r hr)).1
    have hzero : w.1 - x.1 = 0 := sub_eq_zero.mpr hfirst.symm
    convert (hb.const_mul (trans i x).d).sub (hd.const_mul (trans i x).b) using 1
    rw [hzero]
    unfold U
    ring
  have h01 : g 0 = g 1 := by
    have ho : line x w 1 = w := by unfold line; rw [one_smul,add_sub_cancel]
    have hz : line x w 0 = x := by simp [line]
    unfold g
    rw [hz,ho,he,cross,mul_comm,sub_self]
  obtain ⟨r,hr,hr'⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) h01
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hu := (hs _ (hmem _ (Ioo_subset_Icc_self hr))).2
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hr').resolve_left (mul_pos (freq_pos i) hu).ne')).symm

attribute [local irreducible] U cross Single.trans

/-- A common neighborhood for the reference and moving columns.
The determinant distinguishes every two observation times in it. -/
theorem phase_interval (i : ℕ) (s T : Time) :
    ∃ a b : Time, a < T ∧ T < b ∧
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
        cross i (areas (s,t)) (areas (s,u)) = 0 → t = u := by
  let z := areas (s,T)
  have hz : Positive z := areas_pos (s,T)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (angular_near i hz)
  have hgood := (positive_near hz).and
    ((eventually_mem_set.mpr hA).and (eventually_mem_set.mpr hB))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hgood
  have hc : Continuous (fun t : ℝ => (s.val,t)) := continuous_const.prodMk continuous_id
  have hn : ∀ᶠ t in 𝓝 T.val, (s.val,t) ∈ Metric.ball z r :=
    (hc.tendsto T.val).eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds z hr))
  obtain ⟨l,h,⟨hl,hh⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_iff.mp hn)
  obtain ⟨a,hla,ha⟩ := exists_between hl
  obtain ⟨b,hb,hbh⟩ := exists_between hh
  have ha' : 0 < a := (hr' (hsub ⟨hla,ha.trans hh⟩)).1.2
  have hb' : 0 < b := ha'.trans (ha.trans hb)
  have hmem : ∀ t ∈ Icc (⟨a,ha'⟩ : Time) ⟨b,hb'⟩, areas (s,t) ∈ Metric.ball z r :=
    fun _ ht => hsub ⟨hla.trans_le ht.1,lt_of_le_of_lt ht.2 hbh⟩
  refine ⟨⟨a,ha'⟩,⟨b,hb'⟩,ha,hb,?_⟩
  intro t ht u hu he
  refine Subtype.ext (cross_zero_eq (i := i) (x := areas (s,t)) (w := areas (s,u))
    (convex_ball z r) ?_
    (hmem t ht) (hmem u hu) rfl he)
  intro p hp
  exact ⟨(hr' hp).1,hAB (show (areas (s,t),p) ∈ A ×ˢ B from
    ⟨(hr' (hmem t ht)).2.1,(hr' hp).2.2⟩)⟩

#print axioms column_nonzero
#print axioms angular_pos
#print axioms angular_near
#print axioms cross_zero_eq
#print axioms phase_interval

end ADM.Gowdy.LocalSite
