import MovingGaugeShift

/-! # A von Neumann algebra obstruction from the transported volume -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Slice Slice.GroupLaw Slice.Pair
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Op E} {T a : Op E} {x y : E} {τ : ℝ}

/-- Graph-invariance formulation of commutation, with no boundedness or
essential self-adjointness assumption on the two graph relations. -/
structure Preserved (T : Op E) (A : E → E → Prop) : Prop where
  symmetric : ∀ {x y v w}, A x y → A v w → ⟪y,v⟫_ℂ = ⟪x,w⟫_ℂ
  map : ∀ {x y}, A x y → A (T x) (T y)

theorem bracket_zero {A B : E → E → Prop} (ht : IsSelfAdjoint T)
    (hA : Preserved T A) (hB : Preserved T B) {u v r s : E}
    (hx : A x u) (hy : B x v) (hr : A v r) (hs : B u s) :
    test T x (r-s) = 0 := by
  have h : ⟪T v,u⟫_ℂ = ⟪v,T u⟫_ℂ := ht.isSymmetric _ _
  rw [test,inner_sub_right,← hA.symmetric (hA.map hx) hr,← hB.symmetric (hB.map hy) hs,h,
    Complex.sub_re,← inner_conj_symm,Complex.conj_re,sub_self,mul_zero]

omit [CompleteSpace E] in
/-- The obstruction is unchanged by taking weak limits of the bracket
vectors on one state. -/
theorem limit_zero {Y : ℕ → E} (he : ∀ n, test T x (Y n) = 0)
    (h : ∀ z : E, Tendsto (fun n => ⟪z,Y n⟫_ℂ) atTop (𝓝 ⟪z,y⟫_ℂ)) :
    test T x y = 0 := by
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp (h (T x))).const_mul 2
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (he n).symm)

def total {ι : Type} [Fintype ι] (d : ι → Term T x) : E := ∑ i, (d i).shift

theorem gap {ι : Type} [Fintype ι] (d : ι → Term T x) (ht : IsSelfAdjoint T)
    (hy : test T x y = 0) :
    (⟪T (x - T x), divergence d x⟫_ℂ).re ≤ 2 * ‖T x‖ * ‖y-total d‖ := by
  have h : (⟪T (x - T x), divergence d x⟫_ℂ).re = test T x (y-total d) := by
    have h' := spatial_test d ht
    unfold test at hy h' ⊢
    rw [total,inner_sub_right,Complex.sub_re]
    linarith
  rw [h,test,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
    (norm_inner_le_norm _ _)) (by norm_num)

/-- No interchange of limits is used. A single weak matrix element of
the target vectors rules out the proposed limit. -/
theorem no_spatial_limit {I : ℕ → Type} [∀ n, Fintype (I n)]
    (d : ∀ n, I n → Term T x) (ht : IsSelfAdjoint T)
    (hy : test T x y = 0)
    {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n in atTop, c ≤ (⟪T (x - T x), divergence (d n) x⟫_ℂ).re) :
    ¬ Tendsto (fun n => ⟪T x,total (d n)⟫_ℂ) atTop (𝓝 ⟪T x,y⟫_ℂ) := by
  intro h
  have he : Tendsto (fun n => test T x (total (d n))) atTop (𝓝 (test T x y)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp h).const_mul 2
  have hi : test T x y ≤ -c := by
    refine le_of_tendsto he ?_
    filter_upwards [hp] with n hn
    rw [total,spatial_test _ ht]
    exact neg_le_neg hn
  linarith

#print axioms bracket_zero
#print axioms limit_zero
#print axioms gap
#print axioms no_spatial_limit
end ADM.MovingGauge
