import GowdyProductSites
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Vacuum overlaps and the exact tail distance between cutoffs -/
noncomputable section
namespace ADM.Gowdy.Product
open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def overlap (h : Vacuum H) (U : ℕ → Op H) (i : ℕ) : ℝ :=
  (⟪h.val,U i h.val⟫_ℂ).re

def deficit (h : Vacuum H) (U : ℕ → Op H) (i : ℕ) := 1 - overlap h U i

structure Restricted (h : Vacuum H) (U : ℕ → Op H) : Prop where
  real : ∀ i, ⟪h.val,U i h.val⟫_ℂ = (overlap h U i : ℂ)
  nonneg : ∀ i, 0 ≤ overlap h U i
  summable : Summable (deficit h U)

variable {h : Vacuum H} {U : ℕ → Op H}

theorem Restricted.of_overlap (a : ℕ → ℝ)
    (he : ∀ i, ⟪h.val,U i h.val⟫_ℂ = (a i : ℂ)) (hn : ∀ i, 0 ≤ a i)
    (hs : Summable (fun i => 1 - a i)) : Restricted h U := by
  have ho : overlap h U = a := funext fun i => by rw [overlap,he,Complex.ofReal_re]
  exact ⟨by rw [ho]; exact he,by rw [ho]; exact hn,by unfold deficit; rw [ho]; exact hs⟩

theorem overlap_le (h : Vacuum H) (U : ℕ → Op H) (i : ℕ) : overlap h U i ≤ 1 := by
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm h.val (U i h.val)).trans
    (by rw [(U i).norm_map, h.property, one_mul]))

theorem deficit_nonneg (h : Vacuum H) (U : ℕ → Op H) (i : ℕ) : 0 ≤ deficit h U i :=
  sub_nonneg.mpr (overlap_le _ _ _)

theorem Restricted.inverse (hu : Restricted h U) : Restricted h (Product.inverse U) := by
  refine Restricted.of_overlap (overlap h U) ?_ hu.nonneg hu.summable
  intro i
  rw [Product.inverse, ← (U i).inner_map_eq_flip, ← inner_conj_symm, hu.real,
    Complex.conj_ofReal]

theorem cutoff_inner (h : Vacuum H) (U : ℕ → Op H) (f : Word h) {m n : ℕ}
    (hf : ∀ i ≥ m, f.val i = h.val) (hmn : m ≤ n) :
    ⟪cutoff h U m (ket f),cutoff h U n (ket f)⟫_ℂ =
      ⟪ket f,ket f⟫_ℂ * ∏ i ∈ Finset.Ico m n, ⟪h.val,U i h.val⟫_ℂ := by
  have ht (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : n ≤ i) :
      (change (Finset.range k) U f).val i = h.val := by
    rw [change_apply, if_neg (show i ∉ Finset.range k by
      exact fun h' => (not_lt.mpr (hk.trans hi)) (Finset.mem_range.mp h')),hf i (hmn.trans hi)]
  rw [cutoff_ket, cutoff_ket, inner_ket _ _ (ht m hmn) (ht n le_rfl),
    inner_ket _ _ hf hf, ← Finset.prod_range_mul_prod_Ico _ hmn]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hmn)
    rw [change_apply,change_apply,if_pos hi,if_pos hi',LinearIsometryEquiv.inner_map_map]
  · refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    have hm : i ∉ Finset.range m := fun e => (not_lt.mpr ha) (Finset.mem_range.mp e)
    rw [change_apply,change_apply,if_neg hm,if_pos (Finset.mem_range.mpr hb),hf i ha]

theorem Restricted.dist_sq (hu : Restricted h U) (f : Word h) {m n : ℕ}
    (hf : ∀ i ≥ m, f.val i = h.val) (hmn : m ≤ n) :
    dist (cutoff h U m (ket f)) (cutoff h U n (ket f)) ^ 2 =
      2 * ‖ket f‖^2 * (1 - ∏ i ∈ Finset.Ico m n, overlap h U i) := by
  have hi : ⟪ket f,ket f⟫_ℂ = ((‖ket f‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  have he := cutoff_inner h U f hf hmn
  rw [hi] at he
  simp_rw [hu.real] at he
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul] at he
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), he,
    (cutoff h U m).norm_map,(cutoff h U n).norm_map]
  change ‖ket f‖^2 - 2 * Complex.re _ + ‖ket f‖^2 = _
  rw [Complex.ofReal_re]
  ring

theorem Restricted.prod_bound (hu : Restricted h U) (s : Finset ℕ) :
    1 - ∏ i ∈ s, overlap h U i ≤ ∑ i ∈ s, deficit h U i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,deficit]
    have hp := Finset.sum_nonneg (s := s) (fun j _ => deficit_nonneg h U j)
    nlinarith [mul_le_mul_of_nonneg_left ih (hu.nonneg i),
      mul_le_mul_of_nonneg_right (overlap_le h U i) hp]

theorem Restricted.dist_bound (hu : Restricted h U) (f : Word h) {m n : ℕ}
    (hf : ∀ i ≥ m, f.val i = h.val) (hmn : m ≤ n) :
    dist (cutoff h U m (ket f)) (cutoff h U n (ket f)) ^ 2 ≤
      2 * ‖ket f‖^2 * ∑ i ∈ Finset.Ico m n, deficit h U i := by
  rw [hu.dist_sq f hf hmn]
  exact mul_le_mul_of_nonneg_left (hu.prod_bound _) (by positivity)

theorem Restricted.ket_cauchy (hu : Restricted h U) (f : Word h) :
    CauchySeq (fun n => cutoff h U n (ket f)) := by
  let d := fun i => 2 * ‖ket f‖^2 * deficit h U i
  have hs : Summable d := hu.summable.mul_left _
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (ε^2) (by positivity)
  let m := max N (level f)
  refine ⟨m,fun n hn => ?_⟩
  have hm : N ≤ m := le_max_left _ _
  have hb := hN n (hm.trans hn) m hm
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hn] at hb
  have hl : ∑ i ∈ Finset.Ico m n, d i < ε^2 :=
    (le_abs_self _).trans_lt hb
  simp only [d, ← Finset.mul_sum] at hl
  have hf (i : ℕ) (hi : m ≤ i) := after_level f i ((le_max_right _ _).trans hi)
  rw [dist_comm]
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp ((hu.dist_bound f hf hn).trans_lt hl)

#print axioms Restricted.of_overlap
#print axioms Restricted.inverse
#print axioms Restricted.dist_sq
#print axioms Restricted.dist_bound
#print axioms Restricted.ket_cauchy
end ADM.Gowdy.Product
