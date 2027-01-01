import TorusCanonicalGentleObserved
/-! # Signed tests and arbitrary finite follow-up measurements -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
open scoped Classical InnerProductSpace BigOperators
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM Positive)
open Trials (Record)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {ι : Type*} {n : ℕ} {A : ι → End} {y : ↥neutral} {z : ι → ℂ} {δ : ℝ}

variable {m : ℕ} {F : Fin m → End}

/-- Averaging against a POVM cannot increase the norm of a signed test. -/
private theorem form_bound {B : End} (ha : IsSelfAdjoint B) (hb : Positive B)
    (x y : ↥neutral) : 2 * (⟪x,B y⟫_ℂ).re ≤ ev x B + ev y B := by
  have h : (⟪y,B x⟫_ℂ).re = (⟪x,B y⟫_ℂ).re := by
    rw [← show ⟪B y,x⟫_ℂ = ⟪y,B x⟫_ℂ from ha.isSymmetric _ _]
    exact inner_re_symm (𝕜:=ℂ) _ _
  have hh := hb (x-y)
  simp only [Pair.Sample.ev_eq,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,h] at hh ⊢
  linarith only [hh]

theorem povm_combination (hF : IsPOVM F) (r : Fin m → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    ‖∑ i, (r i : ℂ) • F i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have he : (∑ i, (r i : ℂ) • F i) x = ∑ i, F i ((r i : ℂ) • x) := by
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_smul]
  rw [he]
  let v := ∑ i, F i ((r i : ℂ) • x)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    form_bound (hF.selfadjoint i) (hF.positive i) v ((r i : ℂ) • x)
  rw [← Finset.mul_sum,← Complex.re_sum,← inner_sum,Finset.sum_add_distrib,
    ← map_sum,hF.total,Pair.Sample.ev_one] at h
  have hv : (⟪v,∑ i, F i ((r i : ℂ) • x)⟫_ℂ).re = ‖v‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [hv] at h
  have hh : ∑ i, ev ((r i : ℂ) • x) (F i) ≤ ‖x‖^2 := by
    refine le_trans (b := ∑ i, ev x (F i)) (Finset.sum_le_sum ?_) ?_
    · intro i _
      rw [Pair.Sequence.ev_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (hF.positive i x) (pow_le_one₀ (abs_nonneg _) (hr i))
    rw [← map_sum,hF.total,Pair.Sample.ev_one]
  change ‖v‖^2 ≤ _
  linarith only [h,hh]

/-- A single real signed test attains the full ℓ¹ discrepancy in the outcome law
of a finite POVM, including an arbitrary multiplier on the reference law. -/
theorem signed_test (hF : IsPOVM F) (x y : ↥neutral) (p : ℝ) :
    ∃ B : End, ‖B‖ ≤ 1 ∧
      (∑ i, |ev x (F i) - p * ev y (F i)|) = |ev x B - p * ev y B| := by
  let r (i : Fin m) : ℝ := if 0 ≤ ev x (F i) - p * ev y (F i) then 1 else -1
  have hr (i : Fin m) : |r i| ≤ 1 := by unfold r; split <;> norm_num
  refine ⟨_,povm_combination hF r hr,?_⟩
  have he : ev x (∑ i, (r i:ℂ) • F i) - p * ev y (∑ i, (r i:ℂ) • F i) =
      ∑ i, |ev x (F i) - p * ev y (F i)| := by
    rw [map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Pair.Sample.ev_real,Pair.Sample.ev_real,mul_left_comm p,← mul_sub]
    unfold r
    split
    · next h => rw [one_mul,abs_of_nonneg h]
    · next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  rw [he,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]

#print axioms povm_combination
#print axioms signed_test

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
