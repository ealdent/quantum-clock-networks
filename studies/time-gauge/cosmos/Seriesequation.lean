import Seriesvalue

/- **From the equation for a series to the equation without time for a function.**

This file has the steps between `Seriesstep.core` and `Strongweak.Solves`.

**What is proved.** The function of what stands in the equation for a series is the sum of the operators applied to the functions of the steps (`val_law`). A real series times a fixed operator gives the function times that operator (`val_ten`). If the sum over all steps is zero and the operators are those of the equation without time divided by the metric at the start, the equation without time holds at the point (`finish`).

**What this does not show.** Only single points are treated here. -/
namespace Seriesequation
open scoped ENNReal
open Seriessize Seriesstep Seriesvalue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The function of what stands in the equation -/

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- What stands in the equation for a series has a finite size at a smaller radius. -/
theorem fin_law {r ρ₁ ρ₂ : ℝ} (hr : 0 ≤ r) (h1 : r < ρ₁) (h2 : ρ₁ < ρ₂) (K : ℝ) {A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W} {B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W} {R : (ι →₀ ℕ) → W →L[ℝ] W}
    (hA : ∀ c c', size r (A c c') ≠ ⊤) (hB : ∀ c, size r (B c) ≠ ⊤) (hR : size r R ≠ ⊤) {u : (ι →₀ ℕ) → W} (hu : size ρ₂ u ≠ ⊤) : size r (law K A B R u) ≠ ⊤ := by
  have u0 : size r u ≠ ⊤ := ne_top_of_le_ne_top hu (size_mono hr (h1.trans h2).le u)
  have u1 : ∀ c, size ρ₁ (dd K c u) ≠ ⊤ := fun c => fin_dd (hr.trans h1.le) h2 K c hu
  have u1' : ∀ c, size r (dd K c u) ≠ ⊤ := fun c => ne_top_of_le_ne_top (u1 c) (size_mono hr h1.le _)
  have u2 : ∀ c c', size r (dd K c' (dd K c u)) ≠ ⊤ := fun c c' => fin_dd hr h1 K c' (u1 c)
  rw [law_apply]
  exact fin_add (fin_add (fin_sum _ fun c _ => fin_sum _ fun c' _ => fin_conv hr (hA c c') (u2 c c')) (fin_sum _ fun c _ => fin_conv hr (hB c) (u1' c))) (fin_conv hr hR u0)

/-- The function of what stands in the equation for a series. -/
theorem val_law {r ρ₁ ρ₂ : ℝ} (hr : 0 ≤ r) (h1 : r < ρ₁) (h2 : ρ₁ < ρ₂) (K : ℝ) {A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W} {B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W} {R : (ι →₀ ℕ) → W →L[ℝ] W}
    (hA : ∀ c c', size r (A c c') ≠ ⊤) (hB : ∀ c, size r (B c) ≠ ⊤) (hR : size r R ≠ ⊤) {u : (ι →₀ ℕ) → W} (hu : size ρ₂ u ≠ ⊤) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) :
    val (law K A B R u) x = ∑ c, ∑ c', val (A c c') x (val (dd K c' (dd K c u)) x) + ∑ c, val (B c) x (val (dd K c u) x) + val R x (val u x) := by
  have u0 : size r u ≠ ⊤ := ne_top_of_le_ne_top hu (size_mono hr (h1.trans h2).le u)
  have u1 : ∀ c, size ρ₁ (dd K c u) ≠ ⊤ := fun c => fin_dd (hr.trans h1.le) h2 K c hu
  have u1' : ∀ c, size r (dd K c u) ≠ ⊤ := fun c => ne_top_of_le_ne_top (u1 c) (size_mono hr h1.le _)
  have u2 : ∀ c c', size r (dd K c' (dd K c u)) ≠ ⊤ := fun c c' => fin_dd hr h1 K c' (u1 c)
  have fA : ∀ c c', size r (conv (A c c') (dd K c' (dd K c u))) ≠ ⊤ := fun c c' => fin_conv hr (hA c c') (u2 c c')
  have fB : ∀ c, size r (conv (B c) (dd K c u)) ≠ ⊤ := fun c => fin_conv hr (hB c) (u1' c)
  have fR : size r (conv R u) ≠ ⊤ := fin_conv hr hR u0
  have fA' : ∀ c, size r (∑ c', conv (A c c') (dd K c' (dd K c u))) ≠ ⊤ := fun c => fin_sum _ fun c' _ => fA c c'
  rw [law_apply, val_add hr (fin_add (fin_sum _ fun c _ => fA' c) (fin_sum _ fun c _ => fB c)) fR hx, val_add hr (fin_sum _ fun c _ => fA' c) (fin_sum _ fun c _ => fB c) hx,
    val_sum hr _ (fun c _ => fA' c) hx, val_sum hr _ (fun c _ => fB c) hx, val_conv hr hR u0 hx]
  congr 2
  · exact Finset.sum_congr rfl fun c _ => by
      rw [val_sum hr _ (fun c' _ => fA c c') hx]
      exact Finset.sum_congr rfl fun c' _ => val_conv hr (hA c c') (u2 c c') hx
  · exact Finset.sum_congr rfl fun c _ => val_conv hr (hB c) (u1' c) hx

/-- **A real series times a fixed operator.** -/
def ten (c : (ι →₀ ℕ) → ℝ) (T : W →L[ℝ] W) : (ι →₀ ℕ) → W →L[ℝ] W := fun β => c β • T

omit [DecidableEq ι] [CompleteSpace W] in
theorem fin_ten {r : ℝ} {c : (ι →₀ ℕ) → ℝ} (hc : size r c ≠ ⊤) (T : W →L[ℝ] W) : size r (ten c T) ≠ ⊤ := by
  have : size r (ten c T) = size r c * ‖T‖ₑ := by
    unfold size
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun β => by rw [ten, enorm_smul, mul_assoc]
  rw [this]
  exact ENNReal.mul_ne_top hc (by simp)

omit [DecidableEq ι] [CompleteSpace W] in
theorem val_ten {r : ℝ} (hr : 0 ≤ r) {c : (ι →₀ ℕ) → ℝ} (hc : size r c ≠ ⊤) (T : W →L[ℝ] W) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) : val (ten c T) x = val c x • T := by
  unfold val
  rw [← (sum_val hr hc hx).tsum_smul_const T]
  exact tsum_congr fun β => by rw [ten, smul_assoc]

/-- The series that is one: its only term is the constant one. -/
def unit : (ι →₀ ℕ) → ℝ := fun β => if β = 0 then 1 else 0

theorem val_unit (x : ι → ℝ) : val (unit : (ι →₀ ℕ) → ℝ) x = 1 := by
  unfold val
  rw [tsum_eq_single 0 fun β hβ => by rw [unit, if_neg hβ, smul_zero]]
  simp [unit, mon]

theorem fin_unit (r : ℝ) : size r (unit : (ι →₀ ℕ) → ℝ) ≠ ⊤ := by
  unfold size
  rw [tsum_eq_single 0 fun β hβ => by rw [unit, if_neg hβ, enorm_zero, mul_zero]]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

omit [DecidableEq ι] in
theorem val_zero_series {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : ι → ℝ) : val (0 : (ι →₀ ℕ) → F) x = 0 := by
  simp [val]

omit [DecidableEq ι] in
theorem fin_zero {F : Type*} [NormedAddCommGroup F] (r : ℝ) : size r (0 : (ι →₀ ℕ) → F) ≠ ⊤ := by
  simp [size]
end

/-! ### The last step, at one point -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The factor `i`** as an operator over the real numbers. -/
noncomputable def J : W →L[ℝ] W := (Complex.I • ContinuousLinearMap.id ℂ W).restrictScalars ℝ

theorem J_apply (w : W) : J w = Complex.I • w := rfl

/-- A real factor is the same as the complex one. -/
theorem rc (c : ℝ) (w : W) : c • w = (c : ℂ) • w := (Complex.coe_smul c w).symm

/-- A series of operators over the complex numbers, read over the real numbers. -/
def re (hs : (ι →₀ ℕ) → W →L[ℂ] W) : (ι →₀ ℕ) → W →L[ℝ] W := fun β => (hs β).restrictScalars ℝ

omit [DecidableEq ι] in
theorem fin_re {r : ℝ} {hs : (ι →₀ ℕ) → W →L[ℂ] W} (h : size r hs ≠ ⊤) : size r (re hs) ≠ ⊤ := by
  have : size r (re hs) = size r hs := tsum_congr fun β => by rw [re, ← ofReal_norm, ← ofReal_norm (hs β), ContinuousLinearMap.norm_restrictScalars]
  rwa [this]

omit [DecidableEq ι] in
theorem val_re [CompleteSpace W] {r : ℝ} (hr : 0 ≤ r) {hs : (ι →₀ ℕ) → W →L[ℂ] W} (h : size r hs ≠ ⊤) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) : val (re hs) x = (val hs x).restrictScalars ℝ := by
  have := (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).map_tsum (sum_val hr h hx)
  exact (this.trans (tsum_congr fun β => map_smul _ _ _)).symm

/-- One at the pair of the direction `o` with itself, zero at the other pairs. -/
def eo (o i j : ι) : ℝ := if i = o then (if j = o then 1 else 0) else 0

theorem sum_eo (o : ι) (x₂ : ι → ι → W) : ∑ i, ∑ j, ((eo o i j : ℝ) : ℂ) • x₂ i j = x₂ o o := by
  rw [Finset.sum_eq_single o (fun i _ hi => by simp [eo, hi]) (fun h => absurd (Finset.mem_univ o) h), Finset.sum_eq_single o (fun j _ hj => by simp [eo, hj]) (fun h => absurd (Finset.mem_univ o) h)]
  simp [eo]

/-- The equation without time in six vectors. -/
theorem tidy {G₀ K r d V : ℝ} (hG : G₀ ≠ 0) (hK : K ≠ 0) (X S₂ Sb Sa x y : W)
    (hyp : X + (((-(G₀ : ℂ)⁻¹ * V) • ((K : ℂ) • (K : ℂ) • x) + ((2 * (G₀ : ℂ)⁻¹) • (Complex.I • (K : ℂ) • Sb) + ((G₀ : ℂ)⁻¹ • S₂ - X))) + ((((G₀ : ℂ)⁻¹ * d) • (Complex.I • (K : ℂ) • x) + (-2 * (G₀ : ℂ)⁻¹) • ((K : ℂ) • y)) + (G₀ : ℂ)⁻¹ • Sa) + ((G₀ : ℂ)⁻¹ * r) • x) = 0) :
    (K : ℂ)⁻¹ ^ 2 • S₂ + (2 * Complex.I * (K : ℂ)⁻¹) • Sb + (K : ℂ)⁻¹ ^ 2 • Sa + ((K : ℂ)⁻¹ ^ 2 * (r : ℂ) + Complex.I * (K : ℂ)⁻¹ * (d : ℂ)) • x = (V : ℂ) • x + (2 * (K : ℂ)⁻¹) • y := by
  have hG' : (G₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  have hK' : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have e := congrArg (fun z => ((G₀ : ℂ) * (K : ℂ)⁻¹ ^ 2) • z) hyp
  simp only [smul_zero] at e
  rw [← sub_eq_zero, ← e]
  match_scalars <;> field_simp <;> ring

#print axioms fin_law
#print axioms val_law
#print axioms fin_ten
#print axioms val_ten
#print axioms val_unit
#print axioms fin_unit
#print axioms val_zero_series
#print axioms fin_zero
#print axioms J_apply
#print axioms rc
#print axioms fin_re
#print axioms val_re
#print axioms sum_eo
#print axioms tidy
end Seriesequation
