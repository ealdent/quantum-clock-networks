import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Collective measurement bounds for independent pure preparations -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Test
open scoped InnerProductSpace ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {x y : E} {X Y : F} {A : F →L[ℂ] F}

private theorem residual (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - ⟪y,x⟫_ℂ • y‖ = Real.sqrt (1 - ‖⟪x,y⟫_ℂ‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (x - ⟪y,x⟫_ℂ • y)),
    norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,hx,hy,mul_one,
    ← inner_conj_symm y x,RCLike.norm_conj,mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,RCLike.re_to_complex,Complex.ofReal_re]
  congr 1
  ring

/-- The complex expectation gap for any contraction on two unit vectors.
The cancellation uses two perpendicular residuals and is independent of phase. -/
theorem contraction (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hA : ‖A‖ ≤ 1) :
    ‖⟪X,A X⟫_ℂ - ⟪Y,A Y⟫_ℂ‖ ≤ 2 * Real.sqrt (1 - ‖⟪X,Y⟫_ℂ‖^2) := by
  have he (z : F) : ‖A z‖ ≤ ‖z‖ := by simpa using A.le_of_opNorm_le hA z
  have eq : ⟪X,A X⟫_ℂ - ⟪Y,A Y⟫_ℂ =
      ⟪X,A (X - ⟪Y,X⟫_ℂ • Y)⟫_ℂ - ⟪Y - ⟪X,Y⟫_ℂ • X,A Y⟫_ℂ := by
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right,inner_sub_left,inner_smul_left,
      inner_conj_symm]
    abel
  rw [eq,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hX,one_mul,← residual hX hY]
    exact he _
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [residual hY hX,← inner_conj_symm Y X,RCLike.norm_conj]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ((he Y).trans_eq hY)

private theorem deficit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1 - ‖⟪x,y⟫_ℂ‖^2 ≤ ‖x-y‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),hx,hy,RCLike.re_to_complex]
  linarith only [sq_nonneg (1-‖⟪x,y⟫_ℂ‖),
    (le_abs_self _).trans (Complex.abs_re_le_norm ⟪x,y⟫_ℂ)]

private theorem deficit_product {ι : Type*} (s : Finset ι) (u v : ι → E)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    1 - (∏ i ∈ s, ‖⟪u i,v i⟫_ℂ‖)^2 ≤ ∑ i ∈ s, ‖u i - v i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : ‖⟪u i,v i⟫_ℂ‖ ^ 2 ≤ 1 := by
      apply pow_le_one₀ (norm_nonneg _)
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hu,hv,one_mul])
    rw [Finset.prod_insert hi,Finset.sum_insert hi,mul_pow]
    have hsum := Finset.sum_nonneg (s := s)
      (fun j _ => sq_nonneg ‖u j - v j‖)
    have h := (mul_le_mul_of_nonneg_left ih (sq_nonneg ‖⟪u i,v i⟫_ℂ‖)).trans
      (mul_le_of_le_one_left hsum hp)
    linarith only [h,deficit (hu i) (hv i)]

/-- The norm of the inner product is the only requirement on the joint
encoding. This includes arbitrary common isometries and individual phases.
The copies may use different states, for instance at different clock times. -/
theorem product {m : ℕ} {u v : Fin m → E} {d : ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hd : 0 ≤ d)
    (he : ∀ i, ‖u i - v i‖ ≤ d)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hprod : ‖⟪X,Y⟫_ℂ‖ = ∏ i, ‖⟪u i,v i⟫_ℂ‖) (hA : ‖A‖ ≤ 1) :
    ‖⟪X,A X⟫_ℂ - ⟪Y,A Y⟫_ℂ‖ ≤ 2 * Real.sqrt m * d := by
  refine (contraction hX hY hA).trans ?_
  have h := (deficit_product Finset.univ u v hu hv).trans
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (he i) 2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [hprod,mul_assoc,← Real.sqrt_sq hd,← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)

theorem copies {m : ℕ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hp : ⟪X,Y⟫_ℂ = ⟪x,y⟫_ℂ^m) (hA : ‖A‖ ≤ 1) :
    ‖⟪X,A X⟫_ℂ - ⟪Y,A Y⟫_ℂ‖ ≤ 2 * Real.sqrt m * ‖x-y‖ :=
  product (u := fun _ : Fin m => x) (v := fun _ => y) (fun _ => hx) (fun _ => hy)
    (norm_nonneg _) (fun _ => le_rfl) hX hY (by simp [hp,norm_pow]) hA

/-- A common operational bound for every contraction, including joint observables. -/
def Bound (δ : ℝ) (X Y : F) : Prop :=
  ∀ A : F →L[ℂ] F, ‖A‖ ≤ 1 → ‖⟪X,A X⟫_ℂ - ⟪Y,A Y⟫_ℂ‖ ≤ δ

variable [CompleteSpace F] {δ : ℝ}

/-- An event effect on a Hilbert space. The order interval is imposed on
quadratic forms, so this applies to the sum of effects in any decision event. -/
structure Effect (A : F →L[ℂ] F) : Prop where
  hermitian : IsSelfAdjoint A
  bounds : ∀ z, 0 ≤ (⟪z,A z⟫_ℂ).re ∧ (⟪z,A z⟫_ℂ).re ≤ ‖z‖^2

theorem Effect.bipolar (hA : Effect A) : ‖A + A - 1‖ ≤ 1 := by
  let B := A + A - 1
  have hs : IsSelfAdjoint B := (hA.hermitian.add hA.hermitian).sub (IsSelfAdjoint.one _)
  have hb (z : F) : |(⟪z,B z⟫_ℂ).re| ≤ ‖z‖^2 := by
    have hz : (⟪z,z⟫_ℂ).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    change |(⟪z,A z + A z - z⟫_ℂ).re| ≤ _
    rw [inner_sub_right,inner_add_right,Complex.sub_re,Complex.add_re,hz,abs_le]
    constructor <;> linarith only [(hA.bounds z).1,(hA.bounds z).2]
  apply B.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : ⟪B x,B x⟫_ℂ = ⟪x,B (B x)⟫_ℂ := hs.isSymmetric _ _
  have hn : (⟪B x,B x⟫_ℂ).re = ‖B x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hp := (abs_le.mp (hb (x + B x))).2
  have hm := (abs_le.mp (hb (x - B x))).1
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,← he,
    Complex.add_re,Complex.add_re,Complex.add_re,hn,norm_add_sq (𝕜 := ℂ)] at hp
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← he,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hn,norm_sub_sq (𝕜 := ℂ)] at hm
  linarith only [hp,hm]

/-- Every event probability differs by at most half the contraction bound. -/
theorem Bound.event (h : Bound δ X Y) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hA : Effect A) : |(⟪X,A X⟫_ℂ).re - (⟪Y,A Y⟫_ℂ).re| ≤ δ / 2 := by
  have he := (Complex.abs_re_le_norm _).trans (h _ hA.bipolar)
  have hx : (⟪X,X⟫_ℂ).re = ‖X‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hy : (⟪Y,Y⟫_ℂ).re = ‖Y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,inner_sub_right,inner_add_right,
    Complex.sub_re,Complex.add_re,hx,hy,hX,hY] at he
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2]

/-- Equal priors, decide for X on the event and for Y on its complement. -/
theorem Bound.success (h : Bound δ X Y) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hA : Effect A) :
    ((⟪X,A X⟫_ℂ).re + (1 - (⟪Y,A Y⟫_ℂ).re)) / 2 ≤ 1/2 + δ/4 := by
  linarith only [(abs_le.mp (h.event hX hY hA)).2]

variable {ι : Type*} [Fintype ι] {B : ι → F →L[ℂ] F}

/-- Each decision event of a general finite POVM is itself an effect. -/
theorem effect_sum (hs : ∀ i, IsSelfAdjoint (B i))
    (hp : ∀ i z, 0 ≤ (⟪z,B i z⟫_ℂ).re) (hc : ∑ i, B i = 1) (s : Finset ι) :
    Effect (∑ i ∈ s, B i) := by
  constructor
  · unfold IsSelfAdjoint
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => hs i
  intro z
  rw [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine ⟨Finset.sum_nonneg fun i _ => hp i z,?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => hp i z)).trans_eq ?_
  rw [← Complex.re_sum,← inner_sum,← ContinuousLinearMap.sum_apply,hc,
    ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The L¹ difference of the complete outcome laws is at most δ,
equivalently their total variation distance is at most δ/2. -/
theorem Bound.variation (h : Bound δ X Y) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hs : ∀ i, IsSelfAdjoint (B i)) (hp : ∀ i z, 0 ≤ (⟪z,B i z⟫_ℂ).re)
    (hc : ∑ i, B i = 1) :
    ∑ i, |(⟪X,B i X⟫_ℂ).re - (⟪Y,B i Y⟫_ℂ).re| ≤ δ := by
  let f := fun i => (⟪X,B i X⟫_ℂ).re - (⟪Y,B i Y⟫_ℂ).re
  have hb (s : Finset ι) : |∑ i ∈ s, f i| ≤ δ/2 := by
    have he := h.event hX hY (effect_sum hs hp hc s)
    simpa only [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum,
      ← Finset.sum_sub_distrib,f] using he
  let u := Finset.univ.filter (fun i => 0 ≤ f i)
  let v := Finset.univ.filter (fun i => ¬ 0 ≤ f i)
  have ha : ∑ i, |f i| = (∑ i ∈ u, f i) - ∑ i ∈ v, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ f i),
      sub_eq_add_neg,← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2)
      (Finset.sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2))
  change ∑ i, |f i| ≤ δ
  rw [ha]
  linarith only [(abs_le.mp (hb u)).2,(abs_le.mp (hb v)).1]

#print axioms effect_sum
#print axioms Bound.variation
#print axioms Effect.bipolar
#print axioms Bound.event
#print axioms Bound.success
#print axioms contraction
#print axioms product
#print axioms copies

end ADM.Quantum.Sharp.Free.Test
