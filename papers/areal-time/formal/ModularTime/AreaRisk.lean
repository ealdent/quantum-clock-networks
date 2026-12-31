import ModularTime.AreaFluctuation
import ModularTime.AreaDesign

/-! The full panel has a controlled second moment even for entangled inputs.
A random schedule adds at most the sum of the allocated second moments. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Pair
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n b d u : ι → ℝ} {E T : ℝ} {m : ℕ}

theorem weighted_Cauchy (w f : ι → ℝ) (hb : ∀ i, 0 < b i) :
    (∑ i, w i*f i)^2 ≤ (∑ i, (w i)^2/b i) * ∑ i, b i*(f i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => w i / √(b i)) (fun i => √(b i)*f i)
  have he (i : ι) : w i / √(b i) * (√(b i)*f i) = w i*f i := by
    have := hb i
    field_simp
  simpa only [he,div_pow,mul_pow,Real.sq_sqrt (hb _).le] using h

/-- The m preparations are represented simultaneously. Only the aggregate
excitation constraint enters. The right hand side includes the extra
variance allowance for independent random selection of slots. -/
theorem full_panel_bound (A : Blocks (Fin m × ι) H) (ψ : H)
    (hψ : ‖ψ‖ = 1) (hm : 0 < (m : ℝ)) (hn : n ∈ feasible m T)
    (hb : ∀ i, 0 < b i) (hE : ∀ i, b i*d i = E)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 ≤ u i)
    (hbudget : ∑ j, b j.2 * ‖A.Q j ψ‖^2 ≤ m*E/2) :
    let w := weight d u n
    let v := residual d u n
    ‖∑ j : Fin m × ι, (w j.2 / m) • A.B j ψ‖^2 + (∑ i, n i*(v i)^2) ≤
      3 * value d u n := by
  let w := weight d u n
  let v := residual d u n
  have h0 (i : ι) : 0 ≤ n i := hn.1.1 i
  have hw (i : ι) : 0 ≤ w i :=
    mul_nonneg (h0 i) (div_nonneg (hu i) (add_nonneg zero_le_one (mul_nonneg (hd i) (h0 i))))
  have hfl := A.fluctuation univ (fun j => w j.2 / m) ψ
    (fun j _ => div_nonneg (hw _) hm.le) hψ
  have hs : (∑ j : Fin m × ι, (w j.2/m)^2) ≤ ∑ i, n i*(v i)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    change (m:ℝ) * (n i * v i / m)^2 ≤ _
    rw [div_pow,mul_pow,← mul_div_assoc,sq (m:ℝ),mul_div_mul_left _ _ hm.ne']
    rw [div_le_iff₀ hm]
    have hle : n i ≤ m := hn.1.2 i
    nlinarith only [mul_nonneg (mul_nonneg (h0 i) (sub_nonneg.mpr hle)) (sq_nonneg (v i))]
  have he : (∑ j : Fin m × ι, w j.2/m * ‖A.Q j ψ‖)^2 ≤
      (∑ i, d i*(w i)^2)/2 := by
    refine (weighted_Cauchy _ _ (fun j : Fin m × ι => hb j.2)).trans ?_
    refine (mul_le_mul_of_nonneg_left hbudget (sum_nonneg (fun j _ =>
      div_nonneg (sq_nonneg _) (hb j.2).le))).trans_eq ?_
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_sum,sum_mul,sum_div]
    apply sum_congr rfl
    intro i _
    have := hb i
    rw [← hE i]
    field_simp
  have hbal : (∑ i, d i*(w i)^2) + (∑ i, n i*(v i)^2) = value d u n := balance hd hn u
  have hnn := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hd i) (sq_nonneg (w i)))
  change ‖∑ j : Fin m × ι, (w j.2 / m) • A.B j ψ‖^2 + (∑ i, n i*(v i)^2) ≤ _
  linarith only [hfl,hs,he,hbal,hnn]

/-- An independent random slot has label probabilities n_i/(mB), with
unused mass assigned to a zero contribution. y is any fixed binary panel. -/
theorem slot_moments (n v y : ι → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (hn : ∀ i, 0 ≤ n i) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    (τ * ∑ i, n i/τ * (v i*y i)) = (∑ i, (n i*v i)*y i) ∧
    (τ * ∑ i, n i/τ * (v i*y i)^2) ≤ ∑ i, n i*(v i)^2 := by
  constructor
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    have := hn i
    rcases hy i with he|he
    · rw [he,mul_zero]; simp; positivity
    · rw [he,mul_one]; field_simp; exact le_rfl

end ModularTime.Gowdy.Design
