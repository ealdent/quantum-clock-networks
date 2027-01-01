import SplitIIDPair

/-! # Quantitative Gaussian approximation of each fixed moment -/
noncomputable section
namespace ADM.Split.IID
open Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem continuous_gaussian (k : ℕ) : Continuous (fun z : ℂ => gaussian z k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [gaussian]; exact continuous_const
  | one => simp only [gaussian]; exact continuous_const
  | more k ih _ =>
    simp only [gaussian]
    exact (continuous_const.mul continuous_id).mul ih

theorem estimate_on (k : ℕ) (B : ℕ → ℝ) (V : ℂ) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι E : Type} [Ring E] [Algebra ℂ E]
      (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (δ : ℝ) (T : Finset ι),
      Row L K b V B → 0 ≤ δ → δ ≤ 1 → (∑ x ∈ T, ‖b x‖^2) ≤ D → (∀ x, ‖b x‖ ≤ δ) →
      ‖moment L K b T k - gaussian (covariance V b T) k‖ ≤ C * δ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro ι E _ _ L K b δ T h hδ _ _ _
    rw [moment,pow_zero,h.unit,gaussian,sub_self,norm_zero,one_mul]
    exact hδ
  | one =>
    refine ⟨1,by norm_num,?_⟩
    intro ι E _ _ L K b δ T h hδ _ _ _
    simpa only [moment,pow_one,total,map_sum,map_smul,h.centered,smul_zero,sum_const_zero,
      gaussian,sub_self,norm_zero,one_mul] using hδ
  | more k ih _ =>
    obtain ⟨C,hC,hi⟩ := ih
    obtain ⟨M,hM,hm⟩ := bounded B V D k
    let R := D * pairCoeff B V k M + ((k:ℝ)+1) * (‖V‖ * D) * C
    refine ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro ι E _ _ L K b δ T h hδ hδ' hT hb
    have he := hi L K b δ T h hδ hδ' hT hb
    have hr := h.recursion hδ hδ' hT hb hM.le hm
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 R) hδ)
    rw [gaussian]
    apply (norm_sub_le_norm_sub_add_norm_sub _
      (((k:ℂ)+1) * covariance V b T * moment L K b T k) _).trans
    unfold R
    rw [add_mul _ _ δ]
    apply add_le_add hr
    rw [←mul_sub,norm_mul,norm_mul,norm_succ,mul_assoc _ C δ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (covariance_bound V hT) (by positivity))
      he (norm_nonneg _) (by positivity)

/-- The constant is chosen before the finite index type, algebra, state,
variables and coefficients. Complex weights enter the covariance by squares. -/
theorem estimate (k : ℕ) (B : ℕ → ℝ) (V : ℂ) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι E : Type} [Fintype ι] [Ring E] [Algebra ℂ E]
      (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (δ : ℝ),
      Row L K b V B → 0 ≤ δ → δ ≤ 1 → (∑ x, ‖b x‖^2) ≤ D → (∀ x, ‖b x‖ ≤ δ) →
      ‖L ((∑ x, b x • K x)^k) - gaussian (V * ∑ x, b x ^ 2) k‖ ≤ C * δ := by
  obtain ⟨C,hC,h⟩ := estimate_on k B V D hD
  exact ⟨C,hC,fun L K b δ => h L K b δ univ⟩

open Filter
open scoped Topology

/-- A triangular array version. Both the index set and the algebra can change
along the filter. Each fixed moment converges when the maximum weight
vanishes and the scalar covariance converges. -/
theorem tendsto_moment {J : Type} {a : Filter J} {ι E : J → Type}
    [∀ j, Fintype (ι j)] [∀ j, Ring (E j)] [∀ j, Algebra ℂ (E j)]
    {L : ∀ j, E j →ₗ[ℂ] ℂ} {K : ∀ j, ι j → E j} {b : ∀ j, ι j → ℂ}
    {δ : J → ℝ} {D : ℝ} {B : ℕ → ℝ} {V z : ℂ} (k : ℕ)
    (hrow : ∀ᶠ j in a, Row (L j) (K j) (b j) V B)
    (hD : 0 < D) (hm : ∀ᶠ j in a, (∑ x, ‖b j x‖^2) ≤ D)
    (hδ : Tendsto δ a (𝓝 0)) (hb : ∀ᶠ j in a, ∀ x, ‖b j x‖ ≤ δ j)
    (hz : Tendsto (fun j => V * ∑ x, b j x ^ 2) a (𝓝 z)) :
    Tendsto (fun j => L j ((∑ x, b j x • K j x)^k)) a (𝓝 (gaussian z k)) := by
  obtain ⟨C,_,h⟩ := estimate k B V D hD
  have hd : Tendsto (fun j => |δ j|) a (𝓝 0) := by simpa using hδ.abs
  let g := fun j => gaussian (V * ∑ x, b j x ^ 2) k
  have hg : Tendsto g a (𝓝 (gaussian z k)) := ((continuous_gaussian k).tendsto z).comp hz
  have he : Tendsto (fun j => L j ((∑ x, b j x • K j x)^k) - g j) a (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hc : Tendsto (fun j => C * |δ j|) a (𝓝 0) := by simpa using hd.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
    filter_upwards [hrow,hm,hb,hd.eventually_le_const zero_lt_one] with j hr hj hu hdj
    exact h _ _ _ _ hr (abs_nonneg _) hdj hj (fun x => (hu x).trans (le_abs_self _))
  simpa only [sub_add_cancel,zero_add] using he.add hg

#print axioms tendsto_moment
#print axioms continuous_gaussian
#print axioms estimate_on
#print axioms estimate
end ADM.Split.IID
