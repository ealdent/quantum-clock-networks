import ConeFrontEdge

/-! # Sharp propagation of the right support edge on the full shape line

The two orientations share a single near-edge peak. The velocity need
only be bounded relative to the initial profile on a right tail.

For a fixed characteristic separation R, choose a point a near B
whose amplitude G dominates the remaining initial profile. In the
square [a,a+R]² the solution is bounded by a constant times G.
Subtracting half the incoming profile cancels its derivative,
so the resulting variation to a nearby point t > B is at most
K G (t-a). At t both endpoints lie beyond B and the solution
vanishes. Choosing K (t-a) < 1/2 excludes cancellation at a in
either orientation. No positivity of the complex signal is used.
-/
noncomputable section
namespace ADM.Cone.KG
open Set
set_option maxHeartbeats 1100000

variable {g h : ℝ → ℂ} {A B C R : ℝ} {P : Field} {U : ℝ × ℝ → ℝ}

namespace Front

private theorem signal_ne {z q : ℂ} {K a t : ℝ}
    (hq : 0 < ‖q‖) (hK : K*(t-a) < 1/2)
    (h : ‖(0 - 0/2) - (z - q/2)‖ ≤ K*‖q‖*(t-a)) : z ≠ 0 := by
  intro hz
  rw [hz, zero_div, sub_zero, zero_sub, zero_sub, neg_neg, norm_div,
    show ‖(2:ℂ)‖ = 2 by norm_num] at h
  have e := mul_lt_mul_of_pos_right hK hq
  linarith only [h,e]

/-- Both orientations have a nonzero value at the same distance from
the edge. The potential is bounded only on the compact square in use. -/
theorem traces (v : ℝ) (hp : ContDiff ℝ 1 P) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (he : RightEdge g B) (hA : A < B) (hC : 0 ≤ C)
    (hbound : ∀ x, A ≤ x → ‖h x‖ ≤ C * ‖g x‖)
    (hR : 0 < R) {l : ℝ} (hl : l < B) :
    ∃ a, l < a ∧ series P (data v g h) (a,a+R) ≠ 0 ∧
      series P (data v g h) (a+R,a) ≠ 0 := by
  obtain ⟨M,hM,hpM⟩ := bounded hp.continuous A (B+R)
  obtain ⟨K,hK,hvar⟩ := relative_variation v hp hg hh hR.le hM hC
  have hd : 0 < (1/2:ℝ) / K := by positivity
  have hcut : max (max l A) (max (B-R) (B-(1/2)/K)) < B :=
    max_lt (max_lt hl hA) (max_lt (sub_lt_self _ hR) (sub_lt_self _ hd))
  obtain ⟨a,ha,haB,hG,hgG⟩ := he.peak hg.continuous hcut
  obtain ⟨hla,haA⟩ := max_lt_iff.mp (max_lt_iff.mp ha).1
  obtain ⟨haR,haK⟩ := max_lt_iff.mp (max_lt_iff.mp ha).2
  have hw : B < min (a+R) (a+(1/2)/K) := lt_min (by linarith) (by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_between hw
  have htR := (lt_min_iff.mp ht').1
  have htK : K*(t-a) < 1/2 :=
    (lt_div_iff₀' hK).mp (by linarith [(lt_min_iff.mp ht').2])
  have hZ : B < a+R := ht.trans htR
  have incl : Icc a (a+R) ⊆ Icc A (B+R) := Icc_subset_Icc haA.le (add_le_add_right haB R)
  have hi := hvar a ‖g a‖ hG.le
    (fun x hx y hy => hpM x (incl hx) y (incl hy))
    (fun x hx => hgG x hx.1)
    (fun x hx => (hbound x (incl hx).1).trans (mul_le_mul_of_nonneg_left (hgG x hx.1) hC))
    t ⟨haB.trans ht.le, htR.le⟩ (a+R) ⟨le_add_of_nonneg_right hR.le, le_rfl⟩
  dsimp only at hi
  rw [series_tail_zero v hp.continuous hg hh he hA hbound ht hZ,
    series_tail_zero v hp.continuous hg hh he hA hbound hZ ht, he.vanish t ht] at hi
  exact ⟨a,hla,signal_ne hG htK hi.1,signal_ne hG htK hi.2⟩

end Front

theorem evolution_rightEdge_of_bound (v : ℝ) (hu : ContDiff ℝ 1 U)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (he : RightEdge g B) (hA : A < B) (hC : 0 ≤ C)
    (hbound : ∀ x, A ≤ x → ‖h x‖ ≤ C * ‖g x‖) (s : ℝ) :
    RightEdge (fun x => evolution v U g h (s,x)) (B + |v*s|) := by
  have hp := coefficient_c1 v hu
  constructor
  · intro x hx
    apply vanished hu hg hh
    · exact fun r hr => he.vanish r (by linarith [hr.1])
    · exact fun r hr => Front.tail_zero he hA hbound r (by linarith [hr.1])
  · intro l hl
    by_cases hs : v * s = 0
    · rw [hs, abs_zero, add_zero] at hl
      obtain ⟨x,hx,hgx⟩ := he.approach l hl
      refine ⟨x,hx,?_⟩
      simpa only [evolution, Function.comp_apply, null, hs, sub_zero, add_zero,
        series_diag v hp hg hh] using hgx
    have hR : 0 < 2 * |v*s| := mul_pos (by norm_num) (abs_pos.mpr hs)
    obtain ⟨a,ha,hn,hp'⟩ := Front.traces v hp hg hh he hA hC hbound hR
      (show l - |v*s| < B by linarith)
    refine ⟨a+|v*s|, by linarith, ?_⟩
    rw [evolution, Function.comp_apply]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · rw [show null v (s,a+|v*s|) = (a,a+2*|v*s|) by
        ext <;> simp only [null, abs_of_neg hneg] <;> ring]
      exact hn
    · rw [show null v (s,a+|v*s|) = (a+2*|v*s|,a) by
        ext <;> simp only [null, abs_of_pos hpos] <;> ring]
      exact hp'

theorem evolution_rightEdge (v : ℝ) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (he : RightEdge g B) (c : ℂ) (s : ℝ) :
    RightEdge (fun x => evolution v U g (fun r => c * g r) (s,x)) (B + |v*s|) :=
  evolution_rightEdge_of_bound v hu hg (contDiff_const.mul (hg.of_le (by norm_num))) he
    (sub_lt_self B zero_lt_one) (norm_nonneg c) (fun x _ => (norm_mul c (g x)).le) s

#print axioms Front.traces
#print axioms evolution_rightEdge_of_bound
#print axioms evolution_rightEdge
end ADM.Cone.KG
