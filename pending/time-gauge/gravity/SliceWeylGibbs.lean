import SliceWeylGibbsModes

/-! # A finite Gibbs trace on the radiative bosonic space

Removing an occupied mode embeds that part of any downward-closed window into the
whole window. Iterating the resulting geometric bound costs one factor per mode,
independent of its maximum multiplicity.
-/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open Finset Filter WaveSharp
open Scalar (omega)
open scoped Topology
set_option maxHeartbeats 500000

/-- Suppress one mode in a finite downward-closed occupation window. -/
private theorem trim (s : ℝ) (k : Momentum) (A : Finset Occ)
    (hd : ∀ j μ, j ::ₘ μ ∈ A → μ ∈ A) :
    (1 - weight s k) * (∑ μ ∈ A, Real.exp (-s * total μ)) ≤
      ∑ μ ∈ A with k ∉ μ, Real.exp (-s * total μ) := by
  let W (μ : Occ) := Real.exp (-s * total μ)
  let push (μ : Occ) : Occ := k ::ₘ μ
  have hi : Function.Injective push := fun _ _ => (Multiset.cons_inj_right _).mp
  have hsub : A.filter (fun μ => k ∈ μ) ⊆ A.image push := by
    intro μ hμ
    obtain ⟨ha,hk⟩ := mem_filter.mp hμ
    have he : k ::ₘ μ.erase k = μ := Multiset.cons_erase hk
    exact mem_image.mpr ⟨μ.erase k,hd k _ (he.symm ▸ ha),he⟩
  have hv : (∑ μ ∈ A with k ∈ μ, W μ) ≤ weight s k * ∑ μ ∈ A, W μ := by
    calc
      _ ≤ ∑ μ ∈ A.image push, W μ := sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => (Real.exp_pos _).le)
      _ = _ := by
        rw [sum_image hi.injOn,mul_sum]
        refine sum_congr rfl fun μ _ => ?_
        simp only [W,push,total_cons,mul_add,Real.exp_add,weight]
  change (1 - weight s k) * (∑ μ ∈ A, W μ) ≤ ∑ μ ∈ A with k ∉ μ, W μ
  linarith only [hv,sum_filter_add_sum_filter_not A (fun μ => k ∈ μ) W]

private theorem geometric {s w : ℝ} (hs : 0 < s) (hw : 0 ≤ w)
    (hu : w ≤ Real.exp (-s)) :
    1 / (1 - w) ≤ Real.exp (w / (1 - Real.exp (-s))) := by
  have h : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hp : 0 < 1 - w := sub_pos.mpr (hu.trans_lt h)
  calc
    _ = w / (1 - w) + 1 := by field_simp; ring
    _ ≤ w / (1 - Real.exp (-s)) + 1 := by
      exact add_le_add_right (div_le_div_of_nonneg_left hw (sub_pos.mpr h)
        (sub_le_sub_left hu 1)) _
    _ ≤ _ := Real.add_one_le_exp _

private theorem finite_bound {s : ℝ} (hs : 0 < s) (S : Finset Momentum)
    (hz : ∀ k ∈ S, (code.symm k).1 ≠ 0)
    (A : Finset Occ) (hd : ∀ j μ, j ::ₘ μ ∈ A → μ ∈ A)
    (ha : ∀ μ ∈ A, ∀ k ∈ μ, k ∈ S) :
    (∑ μ ∈ A, Real.exp (-s * total μ)) ≤
      Real.exp ((∑ k ∈ S, weight s k) / (1 - Real.exp (-s))) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have hsub : A ⊆ {0} := by
      intro μ hμ
      induction μ using Multiset.induction_on with
      | empty => exact mem_singleton_self _
      | cons k μ _ => exact (notMem_empty k (ha _ hμ k (by simp))).elim
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun μ => Real.exp (-s * total μ))
      hsub (fun _ _ _ => (Real.exp_pos _).le)
    simpa [total] using h
  | @insert k S hk ih =>
    let D := A.filter fun μ => k ∉ μ
    have hd' : ∀ j μ, j ::ₘ μ ∈ D → μ ∈ D := by
      intro j μ hμ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hμ
      exact mem_filter.mpr ⟨hd _ _ h₁,fun h => h₂ (Multiset.mem_cons_of_mem h)⟩
    have ha' : ∀ μ ∈ D, ∀ j ∈ μ, j ∈ S := by
      intro μ hμ j hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hμ
      exact (mem_insert.mp (ha μ h₁ j hj)).resolve_left fun h => h₂ (h ▸ hj)
    have hD := ih (fun j hj => hz _ (mem_insert_of_mem hj)) D hd' ha'
    have hw := weight_le hs (hz _ (mem_insert_self _ _))
    have hlt : weight s k < 1 :=
      hw.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
    have hp := sub_pos.mpr hlt
    rw [sum_insert hk,add_div,Real.exp_add]
    calc
      _ ≤ 1 / (1 - weight s k) * ∑ μ ∈ D, Real.exp (-s * total μ) := by
        rw [one_div,← div_eq_inv_mul,le_div_iff₀ hp,mul_comm]
        exact trim s k A hd
      _ ≤ _ := mul_le_mul (geometric hs (Real.exp_pos _).le hw) hD
        (sum_nonneg fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Explicit finite upper bound uniform in the occupation cutoff and without
any restriction on total momentum. -/
theorem trace_bound {s : ℝ} (hs : 0 < s) (A : Finset Occ)
    (ha : ∀ μ ∈ A, ¬HasZero μ) :
    (∑ μ ∈ A, Real.exp (-s * total μ)) ≤
      Real.exp ((∑' k, weight s k) / (1 - Real.exp (-s))) := by
  let B := ∑ μ ∈ A, total μ
  let D := (Low.finite B).toFinset
  have hD (μ : Occ) : μ ∈ D ↔ ¬HasZero μ ∧ total μ ≤ B := (Low.finite B).mem_toFinset
  have hsub : A ⊆ D := fun μ hμ => (hD _).mpr ⟨ha _ hμ,
    single_le_sum (f:=total) (fun j _ => total_nonneg j) hμ⟩
  have hd : ∀ j μ, j ::ₘ μ ∈ D → μ ∈ D := by
    intro j μ hm
    obtain ⟨hn,he⟩ := (hD _).mp hm
    refine (hD _).mpr ⟨?_,?_⟩
    · rintro ⟨k,hk,h₀⟩
      exact hn ⟨k,Multiset.mem_cons_of_mem hk,h₀⟩
    · rw [total_cons] at he
      exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans he
  let S := D.biUnion fun μ => μ.toFinset
  have hz : ∀ k ∈ S, (code.symm k).1 ≠ 0 := by
    intro k hk hk₀
    obtain ⟨μ,hμ,hm⟩ := mem_biUnion.mp hk
    exact ((hD μ).mp hμ).1 ⟨k,Multiset.mem_toFinset.mp hm,hk₀⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)).trans
    ((finite_bound hs S hz D hd (fun μ hμ k hk =>
      mem_biUnion.mpr ⟨μ,hμ,Multiset.mem_toFinset.mpr hk⟩)).trans ?_)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    ((modes hs).sum_le_tsum S (fun _ _ => (Real.exp_pos _).le))
    (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)).le))

theorem bounded {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ A : Finset Occ, (∀ μ ∈ A, ¬HasZero μ) →
      ∑ μ ∈ A, Real.exp (-s * total μ) ≤ C :=
  ⟨_,trace_bound hs⟩

/-- The Gibbs weights themselves are summable on the radiative occupation basis. -/
theorem summable {s : ℝ} (hs : 0 < s) :
    Summable (fun μ : {μ : Occ // ¬HasZero μ} => Real.exp (-s * total μ.val)) := by
  obtain ⟨C,hC⟩ := bounded hs
  refine summable_of_sum_le (c:=C) (fun _ => (Real.exp_pos _).le) fun A => ?_
  have h := hC (A.image Subtype.val) (by
    intro μ hm
    obtain ⟨ν,_,rfl⟩ := mem_image.mp hm
    exact ν.property)
  rwa [sum_image Subtype.val_injective.injOn] at h

#print axioms trace_bound
#print axioms bounded
#print axioms summable
end ADM.Slice.Tidal.Fock.Thermal
