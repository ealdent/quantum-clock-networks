import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A smooth positive function with any prescribed upper bounds near zero

The function is the restriction of a smooth function supported on an
open subset of the plane. The height above the horizontal axis limits the
value on the axis by a compact mean-value estimate.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open Set Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

namespace Thin

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_le (n : ℕ) : radius n ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by simp) |>.trans (by norm_num)

theorem radius_mono : Antitone radius := by
  intro n m h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

private def strip (e : ℕ → ℝ) : Set (ℝ × ℝ) :=
  ⋃ k : ℕ, {p | radius k < |p.1|} ∩ ⋂ i ∈ Finset.range k, {p | |p.2| < e i}

private theorem strip_open (e : ℕ → ℝ) : IsOpen (strip e) :=
  isOpen_iUnion fun _ => (isOpen_lt continuous_const continuous_fst.abs).inter
    (isOpen_biInter_finset fun _ _ => isOpen_lt continuous_snd.abs continuous_const)

private theorem axis_mem {e : ℕ → ℝ} (h : ∀ n, 0 < e n) {t : ℝ} (ht : t ≠ 0) :
    (t,0) ∈ strip e := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
  refine mem_iUnion.mpr ⟨n,hn,?_⟩
  simp only [mem_iInter,mem_setOf_eq,abs_zero]
  exact fun i _ => h i

private theorem high_notMem (e : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : |t| ≤ radius n) :
    (t,e n) ∉ strip e := by
  intro hm
  obtain ⟨k,hk,h⟩ := mem_iUnion.mp hm
  have hn : n < k := lt_of_not_ge fun he => (not_lt_of_ge (ht.trans (radius_mono he))) hk
  have he : |e n| < e n := mem_iInter₂.mp h n (Finset.mem_range.mpr hn)
  exact (not_lt_of_ge (le_abs_self _)) he

private theorem vertical (g : ℝ × ℝ → ℝ) (h : ContDiff ℝ ∞ g) :
    ∃ M : ℝ, 0 < M ∧ ∀ t y : ℝ, |t| ≤ 1 → 0 ≤ y → y ≤ 1 →
      |g (t,0) - g (t,y)| ≤ M*y := by
  let K : Set (ℝ × ℝ) := (Icc (-1:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hu : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (h.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t y ht hy hy'
  have hx : (t,y) ∈ K := ⟨abs_le.mp ht,hy,hy'⟩
  have hz : (t,0) ∈ K := ⟨abs_le.mp ht,le_rfl,zero_le_one⟩
  have he := hu.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.differentiable (by simp) p) hC hx hz
  simpa only [Prod.mk_sub_mk,sub_self,zero_sub,Prod.norm_def,norm_zero,norm_neg,
    Real.norm_eq_abs,abs_of_nonneg hy,max_eq_right hy] using
    he.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))

theorem exists_minorant (e : ℕ → ℝ) (h : ∀ n, 0 < e n) (hu : ∀ n, e n ≤ 1) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, 0 ≤ b x) ∧ (∀ x ≠ 0, 0 < b x) ∧
      ∀ n x, |x| ≤ radius n → b x ≤ e n := by
  obtain ⟨g,hs,hg,hr⟩ := (strip_open e).exists_smooth_support_eq
  obtain ⟨M,hM,hm⟩ := vertical g hg
  have hn (x : ℝ) : 0 ≤ g (x,0) := (hr (mem_range_self _)).1
  refine ⟨fun x => g (x,0)/M,?_,fun x => div_nonneg (hn x) hM.le,?_,?_⟩
  · exact (hg.comp (contDiff_id.prodMk contDiff_const)).div_const M
  · intro x hx
    apply div_pos _ hM
    have he : (x,0) ∈ Function.support g := by rw [hs]; exact axis_mem h hx
    exact lt_of_le_of_ne (hn x) (Ne.symm he)
  · intro n x hx
    have he : (x,e n) ∉ Function.support g := by rw [hs]; exact high_notMem e n hx
    have ha := hm x (e n) (hx.trans (radius_le _)) (h n).le (hu n)
    rw [Function.notMem_support.mp he,sub_zero,abs_of_nonneg (hn x)] at ha
    rw [div_le_iff₀ hM,mul_comm]
    exact ha

#print axioms exists_minorant
end Thin
end ADM.Quantum.HJ.Oscillation.Sampling
