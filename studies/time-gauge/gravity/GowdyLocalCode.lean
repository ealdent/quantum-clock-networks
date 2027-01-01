import GowdyLocalCodeBase

/-!
# Uniform estimation of an unknown radius and a final areal time

Exact separation gives a positive prediction gap for each closed error
set avoiding equality. In particular log-radius and log-time are jointly
estimable, including parameter pairs where their numerical values agree.
-/
noncomputable section
namespace ADM.Gowdy.LocalCode
open Set
open scoped Classical
open Weyl (Time)
open Single (Point discrepancy discrepancy_nonneg discrepancy_eq iid empirical ideal_risk)
open Endpoints.Tomography (logs logs_continuous)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

private theorem interval_compact {m M : ℝ} (hm : 0 < m) :
    IsCompact {t : Time | t.val ∈ Icc m M} := by
  let f : Icc m M → Time := fun t => ⟨t.val,hm.trans_le t.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : {t : Time | t.val ∈ Icc m M} = Set.range f := by
    ext t
    constructor
    · intro h
      exact ⟨⟨t.val,h⟩,Subtype.ext rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.property
  rw [he]
  exact isCompact_range hf

theorem rectangle_compact {m M a b : ℝ} (hm : 0 < m) (ha : 0 < a) :
    IsCompact (rectangle m M a b) :=
  (interval_compact (M := M) hm).prod (interval_compact (M := b) ha)

namespace Design
variable {i : ℕ} {s : Time} {K : Set Point} (d : Design i s K)

theorem margin (hK : IsCompact K) {D : Set (Point × Point)} (hc : IsClosed D)
    (he : ∀ z ∈ K, (z,z) ∉ D) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, ∀ w ∈ K, (z,w) ∈ D →
      m ≤ discrepancy (d.code.pred z).chance (d.code.pred w).chance := by
  let gap (p : Point × Point) :=
    discrepancy (d.code.pred p.1).chance (d.code.pred p.2).chance
  have hg : Continuous gap := continuous_finset_sum _ fun j _ =>
    (((d.code.cont j).comp continuous_fst).sub ((d.code.cont j).comp continuous_snd)).pow _
  have hp : ∀ p ∈ (K ×ˢ K) ∩ D, 0 < gap p := by
    rintro ⟨z,w⟩ ⟨⟨hz,hw⟩,hd⟩
    refine lt_of_le_of_ne (discrepancy_nonneg _ _) (fun h => ?_)
    have eq : z = w := d.injective hz hw (congrFun (discrepancy_eq h.symm))
    subst w
    exact he z hz hd
  obtain ⟨m,hm,hg'⟩ := ((hK.prod hK).inter_right hc).exists_forall_le' hg.continuousOn hp
  exact ⟨m,hm,fun z hz w hw hd => hg' (z,w) ⟨⟨hz,hw⟩,hd⟩⟩

theorem closed_bound (hK : IsCompact K) {D : Set (Point × Point)} (hc : IsClosed D)
    (he : ∀ z ∈ K, (z,z) ∉ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ n : ℕ, 0 < n →
      (∑ t ∈ d.code.bad hK z D n, (iid (d.code.pred z) n).chance t) ≤ C / n := by
  obtain ⟨m,hm,hsep⟩ := d.margin hK hc he
  refine ⟨4/m,by positivity,?_⟩
  intro z hz n hn
  let F := d.code.bad hK z D n
  let p := d.code.pred z
  let w := iid p n
  have h : (∑ t ∈ F, w.chance t) * m ≤ 4 * (1 / (n:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ideal_risk p hn) (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.sum_mul,Finset.mul_sum]
    refine le_trans (b := ∑ t ∈ F, 4 * (w.chance t *
      discrepancy (empirical n t) p.chance)) (Finset.sum_le_sum ?_) ?_
    · intro t ht
      obtain ⟨htK,hfit⟩ := d.code.decode_fit hK hz n t
      have hgap := (hsep z hz _ htK (Finset.mem_filter.mp ht).2).trans hfit
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hgap (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (by norm_num)
        (mul_nonneg (sq_nonneg _) (discrepancy_nonneg _ _)))
  exact ((le_div_iff₀ hm).mpr h).trans_eq (by ring)

theorem report_bound (hK : IsCompact K) {Y : Type*} [PseudoMetricSpace Y]
    {report : Point → Y} (hc : Continuous report) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ n : ℕ, 0 < n →
      (∑ t ∈ d.code.bad hK z {p : Point × Point | δ ≤ dist (report p.1) (report p.2)} n,
        (iid (d.code.pred z) n).chance t) ≤ C / n := by
  apply d.closed_bound hK (isClosed_le continuous_const
    ((hc.comp continuous_fst).dist (hc.comp continuous_snd)))
  intro z _
  change ¬δ ≤ dist (report z) (report z)
  rw [dist_self]
  exact hd.not_ge

theorem ideal_bound (hK : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ n : ℕ, 0 < n →
      (∑ t ∈ d.code.bad hK z {p : Point × Point | δ ≤ dist (logs p.1) (logs p.2)} n,
        (iid (d.code.pred z) n).chance t) ≤ C / n :=
  d.report_bound hK logs_continuous hd

end Design

#print axioms rectangle_compact
#print axioms Design.margin
#print axioms Design.closed_bound
#print axioms Design.report_bound
#print axioms Design.ideal_bound

end ADM.Gowdy.LocalCode
