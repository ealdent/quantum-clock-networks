import Truehistory
import Solve

/- **The time along each history is the time of relativity.**

The general theorems are applied to a universe with a size and any number of heavy fields, with any potential.

**What is proved.**

`ages`: a body at rest whose energy is `N q` times its inner energy `H` has the age `τ` with `τ' = N`. For the volume of space as `N` this is the time of relativity, and so the state without time contains the body at all its ages along the history.

`friedmann`: along each history the square of the expansion rate is the sum of the squares of the rates of the fields and the density.

`field`: each field obeys the equation of Klein and Gordon in the expanding space, in the time of relativity.

`only_friedmann`: a state without time gives almost nothing if it is asked about a universe that breaks Friedmann's equation.

What this does not show. That a body at rest has this energy is put in. Space is the same at every place, and there are finitely many heavy variables. -/
namespace Fieldtime
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Truehistory

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The equation of Hamilton stays true along a history.** If `½ ∑ η p² + ½ V` is zero at the start, it is zero at all moments. -/
theorem stays {η : ι → ℝ} {V : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ 3 V) {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) (start : ∑ i, η i * p 0 i ^ 2 + V (q₀ 0) = 0) {s : ℝ} (hs : s ∈ Icc 0 T) : ∑ i, η i * p s i ^ 2 + V (q₀ s) = 0 := by
  have d : ∀ u ∈ Icc 0 T, HasDerivAt (fun u => ∑ i, η i * p u i ^ 2 + V (q₀ u)) 0 u := fun u hu => by
    have a := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((y.pushed u hu i).pow 2).const_mul (η i)
    have q : HasDerivAt q₀ (fun i => η i * p u i) u := hasFDerivAt_pi'.mpr fun i => (y.goes u hu i).hasFDerivAt.congr_fderiv (by ext; simp)
    have b := ((smooth.differentiable (by norm_num)) (q₀ u)).hasFDerivAt.comp_hasDerivAt u q
    refine (a.add b).congr_deriv ?_
    rw [hill_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by simp; ring
  have := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (fun u hu => (d u hu).hasDerivWithinAt) (fun u _ => by simp) ⟨le_rfl, hs.1.trans hs.2⟩ hs
  rw [start, zero_mul, sub_zero] at this
  exact norm_le_zero_iff.mp this

/-- **In every state a body ages by the time of the history.** The energy of the content is `N q • H`: a body at rest with the inner energy `H`, and `N q` is how much time of relativity passes in one unit of the parameter. Then the state says that the body has the age `τ`, the time of relativity along the history. -/
theorem ages [CompleteSpace W] (n : ℕ) {η : ι → ℝ} {V N : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ (n + 3 : ℕ) V) (smooth' : ContDiff ℝ (n + 1 : ℕ) N) {H : W →L[ℂ] W} (self : ∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {τ : ℝ → ℝ} (τ0 : τ 0 = 0) (dτ : ∀ s ∈ Icc 0 T, HasDerivAt τ (N (q₀ s)) s) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ Ψ₂ : ι → (ι → ℝ) → W), Timeless K η along V (fun q => (N q : ℂ) • H) Ψ Ψ₁ Ψ₂ →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ r : Fin j → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∃ φ : ℝ → W, φ 0 = told K R q₀ p M c A Ψ 0 ∧ (∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t) ∧ ∀ s ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ s - φ (τ s)‖ ≤ C / √K * B + C / √K ^ (n + 1) * w := by
  have ch : ContDiff ℝ (n + 1 : ℕ) fun q : ι → ℝ => (N q : ℂ) • H := by
    have e : (fun q : ι → ℝ => (N q : ℂ) • H) = fun q => N q • H := funext fun q => Complex.coe_smul _ _
    rw [e]
    exact smooth'.smul contDiff_const
  obtain ⟨C, C0, hC⟩ := every_history n smooth ch (fun q u v => by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]) T0 R0 y pk
  refine ⟨C, C0, fun K K1 Ψ Ψ₁ Ψ₂ so B B0 hB w hw => ?_⟩
  obtain ⟨φ, φ0, dφ⟩ := Solve.exists_start (A := fun _ : ℝ => (-(Complex.I • H)).restrictScalars ℝ) (fun u => continuous_const) (told K R q₀ p M c A Ψ 0)
  have dφ' : ∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t := fun t => dφ t
  have along_τ : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => φ (τ s)) (-(Complex.I • ((N (q₀ s) : ℂ) • H) (φ (τ s)))) s := fun s hs => by
    refine ((dφ' (τ s)).scomp s (dτ s hs)).congr_deriv ?_
    rw [ContinuousLinearMap.smul_apply, smul_neg, smul_comm, ← Complex.coe_smul]
  exact ⟨φ, φ0, dφ', hC K K1 Ψ Ψ₁ Ψ₂ so B B0 hB w hw (fun s => φ (τ s)) (fun s hs => (along_τ s hs).continuousAt.continuousWithinAt) (fun s hs => along_τ s (Ioo_subset_Icc_self hs)) (by simp only [τ0, φ0])⟩
end

/-! ### The size of space and heavy fields -/

variable {n : ℕ}

/-- The signs in relativity: the size of space has the other sign. -/
def signs (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons (-1) fun _ => 1

/-- The time of relativity that passes in one unit of the parameter: the volume of space. The variable with the number zero is the logarithm of the size. -/
noncomputable def volume (q : Fin (n + 1) → ℝ) : ℝ := Real.exp (3 * q 0)

/-- The potential in the equation without time, if `ρ` is the density of everything but the motion of the fields. -/
noncomputable def dense (ρ : (Fin (n + 1) → ℝ) → ℝ) (q : Fin (n + 1) → ℝ) : ℝ := volume q ^ 2 * ρ q

theorem volume_pos (q : Fin (n + 1) → ℝ) : 0 < volume q := Real.exp_pos _

/-- **Friedmann's equation along every history.** The square of the expansion rate is the density: the motion of the heavy fields and the rest. The rates are for the time of relativity. -/
theorem friedmann {ρ : (Fin (n + 1) → ℝ) → ℝ} (smooth : ContDiff ℝ 3 (dense ρ)) {T : ℝ} {q₀ p : ℝ → Fin (n + 1) → ℝ} (y : History (signs n) (dense ρ) T q₀ p) (start : ∑ i, signs n i * p 0 i ^ 2 + dense ρ (q₀ 0) = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (signs n 0 * p s 0 / volume (q₀ s)) ^ 2 = ∑ k : Fin n, (signs n k.succ * p s k.succ / volume (q₀ s)) ^ 2 + ρ (q₀ s) := by
  have e := stays smooth y start hs
  have v := volume_pos (q₀ s)
  rw [Fin.sum_univ_succ] at e
  simp only [signs, Fin.cons_zero, Fin.cons_succ, dense, one_mul, neg_mul] at e ⊢
  simp only [div_pow, ← Finset.sum_div, neg_sq]
  field_simp
  linarith

/-- The slope of the potential in the direction of a field. -/
theorem hill_dense {ρ : (Fin (n + 1) → ℝ) → ℝ} (d : Differentiable ℝ ρ) (q : Fin (n + 1) → ℝ) (k : Fin n) : hill (dense ρ) q k.succ = volume q ^ 2 * hill ρ q k.succ := by
  have line : HasDerivAt (fun t : ℝ => q + t • along k.succ) (along k.succ) 0 := (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add q).congr_deriv (one_smul ℝ _)
  have at0 : q + (0 : ℝ) • along k.succ = q := by rw [zero_smul, add_zero]
  have size : ∀ t : ℝ, volume (q + t • along k.succ) = volume q := fun t => by
    rw [volume, volume, Pi.add_apply, Pi.smul_apply, along_other (Fin.succ_ne_zero k).symm, smul_zero, add_zero]
  have dv : Differentiable ℝ fun q : Fin (n + 1) → ℝ => volume q := by unfold volume; fun_prop
  have a : HasDerivAt (fun t : ℝ => dense ρ (q + t • along k.succ)) (hill (dense ρ) q k.succ) 0 := by
    have f : DifferentiableAt ℝ (dense ρ) (q + (0 : ℝ) • along k.succ) := ((dv.pow 2).mul d) _
    have := f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) line
    rwa [at0] at this
  have b : HasDerivAt (fun t : ℝ => dense ρ (q + t • along k.succ)) (volume q ^ 2 * hill ρ q k.succ) 0 := by
    have := (d (q + (0 : ℝ) • along k.succ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) line
    rw [at0] at this
    have := this.const_mul (volume q ^ 2)
    simpa only [dense, size] using this
  exact a.unique b

/-- **The equation of a heavy field along every history.** Its rate `f` in the time of relativity changes by `- 3 H f - ½ ρ'`, where `H` is the expansion rate. This is the equation of Klein and Gordon in an expanding space. -/
theorem field {ρ : (Fin (n + 1) → ℝ) → ℝ} (d : Differentiable ℝ ρ) {T : ℝ} {q₀ p : ℝ → Fin (n + 1) → ℝ} (y : History (signs n) (dense ρ) T q₀ p) {s : ℝ} (hs : s ∈ Icc 0 T) (k : Fin n) :
    HasDerivAt (fun s => signs n k.succ * p s k.succ / volume (q₀ s)) ((-3 * (signs n 0 * p s 0 / volume (q₀ s)) * (signs n k.succ * p s k.succ / volume (q₀ s)) - 1 / 2 * hill ρ (q₀ s) k.succ) * volume (q₀ s)) s := by
  have v := volume_pos (q₀ s)
  have dv : HasDerivAt (fun s => volume (q₀ s)) (volume (q₀ s) * (3 * (signs n 0 * p s 0))) s := ((y.goes s hs 0).const_mul 3).exp
  have := ((y.pushed s hs k.succ).const_mul (signs n k.succ)).div dv v.ne'
  refine this.congr_deriv ?_
  rw [hill_dense d]
  simp only [signs, Fin.cons_succ, Fin.cons_zero]
  field_simp
  ring

/-! ### Only universes that obey Friedmann's equation -/

/-- What breaks the equation of Hamilton is what breaks Friedmann's equation, times the square of the volume. -/
theorem broken (ρ : (Fin (n + 1) → ℝ) → ℝ) (q p : Fin (n + 1) → ℝ) :
    ∑ i, signs n i * p i ^ 2 + dense ρ q = volume q ^ 2 * (∑ k : Fin n, (signs n k.succ * p k.succ / volume q) ^ 2 + ρ q - (signs n 0 * p 0 / volume q) ^ 2) := by
  have v := volume_pos q
  rw [Fin.sum_univ_succ]
  simp only [signs, Fin.cons_zero, Fin.cons_succ, dense, one_mul, neg_mul, div_pow, ← Finset.sum_div, neg_sq]
  field_simp
  ring

/-- **A state without time contains only universes that obey Friedmann's equation.** Ask the state about a universe with the expansion rate `H`, the rates `f` of the fields and the density `ρ`. How much `H²` differs from `∑ f² + ρ`, times the answer, is at most `C / √K` times the neighbours of the answer, and a part that falls with any power of `1 / √K`. -/
theorem only_friedmann {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (o : ℕ) {ρ : (Fin (n + 1) → ℝ) → ℝ} {h : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (smooth : ContDiff ℝ (o + 3 : ℕ) (dense ρ)) (smooth' : ContDiff ℝ (o + 1 : ℕ) h) {T R : ℝ} (R0 : 0 < R)
    {q₀ p : ℝ → Fin (n + 1) → ℝ} (y : History (signs n) (dense ρ) T q₀ p) {M : ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet (signs n) (dense ρ) T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ Ψ₂ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Timeless K (signs n) along (dense ρ) h Ψ Ψ₁ Ψ₂ → ∀ s ∈ Icc 0 T,
      ∀ B, 0 ≤ B → (∀ j ≤ o + 2, ∀ r : Fin j → Fin (n + 1), ‖near K R q₀ p M c A Ψ s r‖ ≤ B) →
      volume (q₀ s) ^ 2 * |∑ k : Fin n, (signs n k.succ * p s k.succ / volume (q₀ s)) ^ 2 + ρ (q₀ s) - (signs n 0 * p s 0 / volume (q₀ s)) ^ 2| * ‖told K R q₀ p M c A Ψ s‖ ≤ C / √K * B + C / √K ^ (o + 1) * weight K R q₀ M c Ψ s := by
  obtain ⟨C, C0, hC⟩ := only_true (W := W) o smooth smooth' R0 y pk
  refine ⟨C, C0, fun K K1 Ψ Ψ₁ Ψ₂ so s hs B B0 hB => ?_⟩
  have := hC K K1 Ψ Ψ₁ Ψ₂ so s hs B B0 hB
  rwa [broken, abs_mul, abs_of_nonneg (sq_nonneg _)] at this

#print axioms stays
#print axioms ages
#print axioms volume_pos
#print axioms friedmann
#print axioms hill_dense
#print axioms field
#print axioms broken
#print axioms only_friedmann
end Fieldtime
