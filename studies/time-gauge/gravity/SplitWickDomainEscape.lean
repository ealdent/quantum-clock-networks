import SplitWickDomainTail

/-! # The tenth moment of every bounded packet escaping to high frequencies -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- Uniformly bounded coefficients, a uniformly bounded number of modes,
and eventual disjointness from every fixed finite frequency set. -/
def Escapes (g : ℕ → R) : Prop :=
  ∃ (c : ℕ → Coeff) (M : ℝ) (K : ℕ), 0 ≤ M ∧ (∀ n, packet (c n) = g n) ∧
    (∀ n k, |c n k| ≤ M) ∧ (∀ n, (c n).support.card ≤ K) ∧
    ∀ S : Finset Frequency, ∀ᶠ n in atTop, Disjoint (c n).support S

namespace Escapes
variable {u v : ℕ → R}

theorem add (hu : Escapes u) (hv : Escapes v) : Escapes (u + v) := by
  obtain ⟨c,M,K,hM,hc,hc',hc'',hce⟩ := hu
  obtain ⟨d,N,L,hN,hd,hd',hd'',hde⟩ := hv
  refine ⟨c+d,M+N,K+L,add_nonneg hM hN,?_,?_,?_,?_⟩
  · intro n
    rw [Pi.add_apply,Pi.add_apply,map_add,hc,hd]
  · intro n k
    exact (abs_add_le _ _).trans (add_le_add (hc' n k) (hd' n k))
  · intro n
    exact (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hc'' n) (hd'' n)))
  intro S
  filter_upwards [hce S,hde S] with n hn hm
  exact (Finset.disjoint_union_left.mpr ⟨hn,hm⟩).mono_left Finsupp.support_add

theorem smul (hu : Escapes u) (a : ℝ) : Escapes (a • u) := by
  obtain ⟨c,M,K,hM,hc,hc',hc'',hce⟩ := hu
  refine ⟨a • c,|a| * M,K,mul_nonneg (abs_nonneg _) hM,?_,?_,?_,?_⟩
  · intro n
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,hc]
  · intro n k
    rw [Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hc' n k) (abs_nonneg _)
  · intro n
    exact (Finset.card_le_card Finsupp.support_smul).trans (hc'' n)
  intro S
  filter_upwards [hce S] with n hn
  exact hn.mono_left Finsupp.support_smul

theorem sub (hu : Escapes u) (hv : Escapes v) : Escapes (u - v) := by
  have h : (-1:ℝ) • v = -v := by module
  simpa only [h,sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem single (k : ℕ → Frequency) (hi : Function.Injective k) :
    Escapes (fun n => wave (k n)) := by
  refine ⟨fun n => Finsupp.single (k n) 1,1,1,zero_le_one,?_,?_,?_,?_⟩
  · intro n
    rw [packet,Finsupp.linearCombination_single,one_smul]
  · intro n i
    simp only [Finsupp.single_apply]
    split <;> norm_num
  · intro n
    exact (Finset.card_le_card Finsupp.support_single_subset).trans (Finset.card_singleton _).le
  intro S
  have ha : ∀ᶠ n in atTop, ∀ i ∈ S, k n ≠ i := by
    rw [eventually_all_finset]
    intro i _
    by_cases h : ∃ m, k m = i
    · obtain ⟨m,rfl⟩ := h
      filter_upwards [eventually_gt_atTop m] with n hn
      exact hi.ne hn.ne'
    exact Eventually.of_forall (not_exists.mp h)
  filter_upwards [ha] with n hn
  apply Disjoint.mono_left Finsupp.support_single_subset
  exact Finset.disjoint_singleton_left.mpr (fun h => hn _ h rfl)

end Escapes

/-- A bounded output would force the degree-ten kinetic response along
every escaping packet to tend to zero. -/
theorem tenth_decay {f : R} {B : NormalForm} {v : States}
    (hB : Encodes Cube.scale (normalData f) B) (hv : v ≠ 0) (hb : BoundedColumn B v)
    {u : ℕ → R} (hu : Escapes u) :
    Tendsto (fun n => avg (f * u n ^ 10)) atTop (𝓝 0) := by
  obtain ⟨c,M,K,hM,hc,hc',hc'',hce⟩ := hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let L := M / |Cube.scale|
  let A : ℝ := 11^(K*9) * L^10
  have hA : 0 ≤ A := by unfold A; positivity
  have hp := add_pos_of_nonneg_of_pos hA zero_lt_one
  let δ := ε/(A+1)
  have hδ : 0 < δ := div_pos hε hp
  obtain ⟨S,hS⟩ := high_estimate hB hv hb hδ
  filter_upwards [hce S] with n hn
  obtain ⟨T,P,hP,ht,he⟩ := hS (c n) hn
  have hk := (creation_size (c n).support).trans (Nat.mul_le_mul_right 9 (hc'' n))
  have hsmall := eval_small _ (hP.degree.subst Cube.scale) _ _ (probe_support (c n)) hk hδ.le
    (probe_bound hM (c n) (hc' n)) he
  rw [leading_trace hP ht,hc,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hsmall
  have hs : (1152:ℝ) * |avg (f * u n ^ 10)| ≤ δ * A := by
    have hnorm : ‖(1152:ℂ)‖ = (1152:ℝ) := by norm_num
    rw [hnorm] at hsmall
    refine hsmall.trans_eq ?_
    unfold A L
    ring
  have hr : δ*(A+1) = ε := div_mul_cancel₀ _ hp.ne'
  rw [Real.dist_eq,sub_zero]
  linarith [abs_nonneg (avg (f * u n ^ 10))]

#print axioms Escapes.add
#print axioms Escapes.smul
#print axioms Escapes.sub
#print axioms Escapes.single
#print axioms tenth_decay
end ADM.SplitWick.Domain
