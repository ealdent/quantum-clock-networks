import SliceWaveSharpDomain

/-! # Exact creation and annihilation on the full finite-particle domain -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

variable {N : ℕ} {x : D}

theorem sum_count (k : Momentum) (x : D) :
    Summable fun μ : Occ => (μ.count k:ℝ) * ‖j x μ‖^2 := by
  obtain ⟨N,hN⟩ := below x
  refine ((mass_sum (j x)).summable.mul_left (N:ℝ)).of_nonneg_of_le
    (fun _ => by positivity) fun μ => ?_
  by_cases hm : N < μ.card
  · rw [hN _ hm]; simp
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((Multiset.count_le_card k μ).trans (not_lt.mp hm))) (sq_nonneg _)

def raised (k : Momentum) (x : D) (μ : Occ) := amp (μ.count k) * j x (μ.erase k)
def lowered (k : Momentum) (x : D) (μ : Occ) := amp (μ.count k + 1) * j x (k ::ₘ μ)

theorem raised_sum (k : Momentum) (x : D) : Summable fun μ => ‖raised k x μ‖^2 := by
  have h := ((sum_count k x).add (mass_sum (j x)).summable).hasSum
  refine ((inj k).hasSum_iff (f:=fun μ => ‖raised k x μ‖^2) (fun μ hμ => ?_)).mp
    (h.congr_fun fun μ => ?_) |>.summable
  · simp [raised,absent _ _ hμ]
  · simp only [Function.comp_apply,raised,norm_mul,mul_pow,amp_norm,
      Multiset.count_cons_self,Multiset.erase_cons_head,Nat.cast_add,Nat.cast_one]
    ring

theorem lowered_sum (k : Momentum) (x : D) : Summable fun μ => ‖lowered k x μ‖^2 := by
  refine ((sum_count k x).comp_injective (inj k)).congr fun μ => ?_
  simp only [Function.comp_apply,lowered,norm_mul,mul_pow,amp_norm,Multiset.count_cons_self]

theorem raised_below (k : Momentum) (hx : Below N (j x)) : Below (N+1) (raised k x) := by
  intro μ hμ
  by_cases hm : k ∈ μ
  · have h : N < (μ.erase k).card := by rw [Multiset.card_erase_of_mem hm,Nat.pred_eq_sub_one]; omega
    rw [raised,hx _ h,mul_zero]
  · simp [raised,Multiset.count_eq_zero_of_notMem hm]

theorem lowered_below (k : Momentum) (hx : Below N (j x)) : Below N (lowered k x) := by
  intro μ hμ
  have h : N < (k ::ₘ μ).card := by rw [Multiset.card_cons]; omega
  rw [lowered,hx _ h,mul_zero]

def raise (k : Momentum) : Op where
  toFun x := vec (raised k x) (raised_sum k x) (raised_below k (below x).choose_spec)
  map_add' x y := val_ext fun μ => by
    change raised k (x+y) μ = raised k x μ + raised k y μ
    simp only [raised,map_add,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' c x := val_ext fun μ => by
    change raised k (c • x) μ = c * raised k x μ
    simp only [raised,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def lower (k : Momentum) : Op where
  toFun x := vec (lowered k x) (lowered_sum k x) (lowered_below k (below x).choose_spec)
  map_add' x y := val_ext fun μ => by
    change lowered k (x+y) μ = lowered k x μ + lowered k y μ
    simp only [lowered,map_add,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' c x := val_ext fun μ => by
    change lowered k (c • x) μ = c * lowered k x μ
    simp only [lowered,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem raise_apply (k : Momentum) (x : D) (μ : Occ) :
    j (raise k x) μ = amp (μ.count k) * j x (μ.erase k) := rfl

theorem lower_apply (k : Momentum) (x : D) (μ : Occ) :
    j (lower k x) μ = amp (μ.count k + 1) * j x (k ::ₘ μ) := rfl

theorem adjoint (k : Momentum) (x y : D) :
    ⟪j (raise k x),j y⟫_ℂ = ⟪j x,j (lower k y)⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜:=ℂ) (j (raise k x)) (j y)
  refine ((inj k).hasSum_iff (fun μ hμ => ?_ ) |>.mpr h).unique ?_
  · rw [raise_apply,absent _ _ hμ,amp_zero,zero_mul,inner_zero_left]
  · refine (lp.hasSum_inner (𝕜:=ℂ) (j x) (j (lower k y))).congr_fun fun μ => ?_
    simp only [Function.comp_apply,raise_apply,lower_apply,Multiset.count_cons_self,
      Multiset.erase_cons_head]
    simp [RCLike.inner_apply, mul_assoc,mul_comm]

theorem count_sum (k : Momentum) (x : D) :
    HasSum (fun μ : Occ => (μ.count k:ℝ) * ‖j x μ‖^2) (‖j (lower k x)‖^2) := by
  refine (inj k).hasSum_iff (fun μ hμ => ?_) |>.mp ?_
  · simp [absent _ _ hμ]
  · refine (mass_sum (j (lower k x))).congr_fun fun μ => ?_
    simp only [Function.comp_apply,lower_apply,norm_mul,mul_pow,amp_norm,Multiset.count_cons_self]

theorem lower_bound (hx : Below N (j x)) (s : Finset Momentum) :
    (∑ k ∈ s, ‖j (lower k x)‖^2) ≤ (N:ℝ) * ‖j x‖^2 := by
  apply hasSum_le _ (hasSum_sum fun k (_ : k ∈ s) => count_sum k x)
    ((mass_sum (j x)).mul_left (N:ℝ))
  intro μ
  by_cases hm : N < μ.card
  · simp only [hx μ hm,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero,le_refl]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he := Multiset.sum_count_eq_card (s:=s ∪ μ.toFinset)
    (m:=μ) (fun a ha => Finset.mem_union.mpr (.inr (Multiset.mem_toFinset.mpr ha)))
  have hb := Finset.sum_le_sum_of_subset (f:=fun k => μ.count k)
    (show s ⊆ s ∪ μ.toFinset from Finset.subset_union_left)
  rw [he] at hb
  exact_mod_cast hb.trans (not_lt.mp hm)

#print axioms adjoint
#print axioms lower_bound
end Particles
end ADM.Slice.WaveSharp
