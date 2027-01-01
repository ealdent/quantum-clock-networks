import Seriesstep
import Mathlib.Analysis.Normed.Group.FunctionSeries

/- **The function that a series of powers gives, and its slopes.**

A series `u` of finite size at the radius `ρ` gives the function `val u x = ∑ xᵝ u β` on the cube `|x i| ≤ ρ`.

**What is proved.** The function is continuous on the cube (`val_cont`). Inside the cube it has a slope along each direction, and this slope is the function of the series `D i u` (`val_slope`). The series `D i u` has a finite size at every smaller radius (`size_D`). The function of a product of a series of operators with a series is the operator applied to the vector (`val_conv`). `val` is additive (`val_add`, `val_sum`).

**What this does not show.** Nothing is said outside the cube or about complex arguments. -/
namespace Seriesvalue
open scoped ENNReal
open Finset Seriessize Seriesstep Movingwave

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product of the powers `β` of the coordinates of `x`. -/
def mon (x : ι → ℝ) (β : ι →₀ ℕ) : ℝ := ∏ i, x i ^ β i

/-- **The value of a series** at the point `x`. -/
noncomputable def val (u : (ι →₀ ℕ) → F) (x : ι → ℝ) : F := ∑' β, mon x β • u β

omit [DecidableEq ι] in
theorem mon_add (x : ι → ℝ) (β γ : ι →₀ ℕ) : mon x (β + γ) = mon x β * mon x γ := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem abs_mon_le {x : ι → ℝ} {r : ℝ} (h : ∀ i, |x i| ≤ r) (β : ι →₀ ℕ) : |mon x β| ≤ r ^ tot β := by
  unfold mon tot
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

/-! ### Sizes -/

omit [DecidableEq ι] [NormedSpace ℝ F] in
/-- A finite size gives a sum that converges. -/
theorem sum_size {r : ℝ} (hr : 0 ≤ r) {u : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) : Summable fun β => r ^ tot β * ‖u β‖ := by
  refine (ENNReal.summable_toReal hu).congr fun β => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_enorm]

omit [DecidableEq ι] in
theorem norm_term {r : ℝ} {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) (u : (ι →₀ ℕ) → F) (β : ι →₀ ℕ) : ‖mon x β • u β‖ ≤ r ^ tot β * ‖u β‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mon_le hx β) (norm_nonneg _)

omit [DecidableEq ι] in
theorem sum_val [CompleteSpace F] {r : ℝ} (hr : 0 ≤ r) {u : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) : Summable fun β => mon x β • u β :=
  Summable.of_norm_bounded (sum_size hr hu) (norm_term hx u)

omit [DecidableEq ι] [NormedSpace ℝ F] in
theorem size_add (r : ℝ) (u v : (ι →₀ ℕ) → F) : size r (u + v) ≤ size r u + size r v := by
  unfold size
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun p => by rw [← mul_add]; exact mul_le_mul_left' (enorm_add_le _ _) _

omit [DecidableEq ι] [NormedSpace ℝ F] in
theorem fin_add {r : ℝ} {u v : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) (hv : size r v ≠ ⊤) : size r (u + v) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu, hv⟩) (size_add r u v)

omit [DecidableEq ι] [NormedSpace ℝ F] in
theorem fin_sum {κ : Type*} {r : ℝ} (t : Finset κ) {f : κ → (ι →₀ ℕ) → F} (h : ∀ c ∈ t, size r (f c) ≠ ⊤) : size r (∑ c ∈ t, f c) ≠ ⊤ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [size]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact fin_add (h a (Finset.mem_insert_self a t)) (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

omit [DecidableEq ι] in
theorem fin_smul {r : ℝ} (c : ℝ) {u : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) : size r (c • u) ≠ ⊤ := by
  have : size r (c • u) = ‖c‖ₑ * size r u := by
    unfold size
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun β => by rw [Pi.smul_apply, enorm_smul]; ring
  rw [this]
  exact ENNReal.mul_ne_top (by simp) hu

omit [DecidableEq ι] [NormedSpace ℝ F] in
theorem fin_neg {r : ℝ} {u : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) : size r (-u) ≠ ⊤ := by
  have : size r (-u) = size r u := tsum_congr fun β => by rw [Pi.neg_apply, enorm_neg]
  rwa [this]

theorem tot_single (i : ι) : tot (Finsupp.single i 1) = 1 := by
  simp [tot, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem le_tot (i : ι) (β : ι →₀ ℕ) : β i ≤ tot β :=
  Finset.single_le_sum (f := fun j => β j) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem pow_gap {r ρ : ℝ} (hr : 0 ≤ r) (h : r ≤ ρ) (n : ℕ) : (n + 1) * r ^ n * (ρ - r) ≤ ρ ^ (n + 1) - r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 0 ≤ ρ - r := sub_nonneg.mpr h
    have h3 : 0 ≤ (n + 1 : ℝ) * r ^ n * (ρ - r) := by positivity
    have h4 : r * ((n + 1 : ℝ) * r ^ n * (ρ - r)) ≤ ρ * (ρ ^ (n + 1) - r ^ (n + 1)) := (mul_le_mul_of_nonneg_right h h3).trans (mul_le_mul_of_nonneg_left ih (hr.trans h))
    have e1 : ρ ^ (n + 1 + 1) - r ^ (n + 1 + 1) = ρ * (ρ ^ (n + 1) - r ^ (n + 1)) + r ^ (n + 1) * (ρ - r) := by ring
    have e2 : ((n + 1 : ℕ) + 1 : ℝ) * r ^ (n + 1) * (ρ - r) = r * ((n + 1 : ℝ) * r ^ n * (ρ - r)) + r ^ (n + 1) * (ρ - r) := by push_cast; ring
    rw [e1, e2]
    linarith

theorem pow_gap' {r ρ : ℝ} (hr : 0 ≤ r) (h : r ≤ ρ) (n : ℕ) : (n + 1) * r ^ n * (ρ - r) ≤ ρ ^ (n + 1) := by
  have := pow_gap hr h n
  have : 0 ≤ r ^ (n + 1) := by positivity
  linarith

/-- **The slope of a series has a finite size at every smaller radius.** -/
theorem size_D {r ρ : ℝ} (hr : 0 ≤ r) (h : r < ρ) (i : ι) (u : (ι →₀ ℕ) → F) : size r (D i u) ≤ ENNReal.ofReal (ρ - r)⁻¹ * size ρ u := by
  refine push (f := fun β : ι →₀ ℕ => β + Finsupp.single i 1) (fun β γ h => add_right_cancel h) _ fun β => ?_
  rw [D_apply, enorm_smul, Real.enorm_eq_ofReal (by positivity)]
  refine step (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr h.le)) ?_ _
  rw [tot_add, tot_single, inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr h)]
  have h1 := pow_gap' hr h.le (tot β)
  have h2 : (β i : ℝ) + 1 ≤ tot β + 1 := by exact_mod_cast Nat.succ_le_succ (le_tot i β)
  have h3 : 0 ≤ r ^ tot β * (ρ - r) := mul_nonneg (by positivity) (sub_nonneg.mpr h.le)
  calc r ^ tot β * ((β i : ℝ) + 1) * (ρ - r) = ((β i : ℝ) + 1) * (r ^ tot β * (ρ - r)) := by ring
    _ ≤ ((tot β : ℝ) + 1) * (r ^ tot β * (ρ - r)) := mul_le_mul_of_nonneg_right h2 h3
    _ = ((tot β : ℝ) + 1) * r ^ tot β * (ρ - r) := by ring
    _ ≤ ρ ^ (tot β + 1) := h1

theorem fin_D {r ρ : ℝ} (hr : 0 ≤ r) (h : r < ρ) (i : ι) {u : (ι →₀ ℕ) → F} (hu : size ρ u ≠ ⊤) : size r (D i u) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu) (size_D hr h i u)

/-- A slope or a factor `K` keeps the size finite at every smaller radius. -/
theorem fin_dd {r ρ : ℝ} (hr : 0 ≤ r) (h : r < ρ) (K : ℝ) (c : Option ι) {u : (ι →₀ ℕ) → F} (hu : size ρ u ≠ ⊤) : size r (dd K c u) ≠ ⊤ := by
  rcases c with _ | i
  · exact fin_smul K (ne_top_of_le_ne_top hu (size_mono hr h.le u))
  · exact fin_D hr h i hu

/-- The size of a product is at most the product of the sizes. -/
theorem size_conv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℝ} (hr : 0 ≤ r) (g : (ι →₀ ℕ) → W →L[ℝ] W) (u : (ι →₀ ℕ) → W) : size r (conv g u) ≤ size r g * size r u := by
  unfold size
  calc ∑' β : ι →₀ ℕ, ENNReal.ofReal (r ^ tot β) * ‖conv g u β‖ₑ
      ≤ ∑' β : ι →₀ ℕ, ∑ p ∈ antidiagonal β, (ENNReal.ofReal (r ^ tot p.1) * ‖g p.1‖ₑ) * (ENNReal.ofReal (r ^ tot p.2) * ‖u p.2‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [conv_apply]
        refine (mul_le_mul_left' (enorm_sum_le _ _) _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, tot_add, pow_add, ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal (r ^ tot p.1) * ENNReal.ofReal (r ^ tot p.2) * ‖g p.1 (u p.2)‖ₑ ≤ ENNReal.ofReal (r ^ tot p.1) * ENNReal.ofReal (r ^ tot p.2) * (‖g p.1‖ₑ * ‖u p.2‖ₑ) := mul_le_mul_left' ((g p.1).le_opNorm_enorm _) _
          _ = _ := by ring
    _ = ∑' p : (ι →₀ ℕ) × (ι →₀ ℕ), (ENNReal.ofReal (r ^ tot p.1) * ‖g p.1‖ₑ) * (ENNReal.ofReal (r ^ tot p.2) * ‖u p.2‖ₑ) := anti _
    _ = _ := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
        exact tsum_congr fun γ => by dsimp only; exact ENNReal.tsum_mul_left

theorem fin_conv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℝ} (hr : 0 ≤ r) {g : (ι →₀ ℕ) → W →L[ℝ] W} {u : (ι →₀ ℕ) → W} (hg : size r g ≠ ⊤) (hu : size r u ≠ ⊤) : size r (conv g u) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hg hu) (size_conv hr g u)

/-! ### Values -/

omit [DecidableEq ι] in
theorem val_add [CompleteSpace F] {r : ℝ} (hr : 0 ≤ r) {u v : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) (hv : size r v ≠ ⊤) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) : val (u + v) x = val u x + val v x := by
  unfold val
  rw [← (sum_val hr hu hx).tsum_add (sum_val hr hv hx)]
  exact tsum_congr fun β => by rw [Pi.add_apply, smul_add]

omit [DecidableEq ι] in
theorem val_sum [CompleteSpace F] {κ : Type*} {r : ℝ} (hr : 0 ≤ r) (t : Finset κ) {f : κ → (ι →₀ ℕ) → F} (h : ∀ c ∈ t, size r (f c) ≠ ⊤) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) : val (∑ c ∈ t, f c) x = ∑ c ∈ t, val (f c) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [val]
  | insert a t ha ih =>
    have h' : ∀ c ∈ t, size r (f c) ≠ ⊤ := fun c hc => h c (Finset.mem_insert_of_mem hc)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add hr (h a (Finset.mem_insert_self a t)) (fin_sum t h') hx, ih h']

omit [DecidableEq ι] in
theorem val_smul (c : ℝ) (u : (ι →₀ ℕ) → F) (x : ι → ℝ) : val (c • u) x = c • val u x := by
  unfold val
  rw [← tsum_const_smul'' c]
  exact tsum_congr fun β => by rw [Pi.smul_apply, smul_comm]

omit [DecidableEq ι] in
theorem val_neg (u : (ι →₀ ℕ) → F) (x : ι → ℝ) : val (-u) x = -val u x := by
  unfold val
  rw [← tsum_neg]
  exact tsum_congr fun β => by rw [Pi.neg_apply, smul_neg]

omit [DecidableEq ι] in
/-- The value at the point zero is the constant part. -/
theorem val_zero (u : (ι →₀ ℕ) → F) : val u 0 = u 0 := by
  unfold val
  rw [tsum_eq_single 0 fun β hβ => ?_]
  · simp [mon]
  · obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hβ (Finsupp.ext h)
    have : mon (0 : ι → ℝ) β = 0 := Finset.prod_eq_zero (mem_univ i) (by rw [Pi.zero_apply, zero_pow hi])
    rw [this, zero_smul]

omit [DecidableEq ι] in
/-- **The function of a series is continuous** on the cube of its radius. -/
theorem val_cont [CompleteSpace F] {r : ℝ} (hr : 0 ≤ r) {u : (ι →₀ ℕ) → F} (hu : size r u ≠ ⊤) : ContinuousOn (val u) {x : ι → ℝ | ∀ i, |x i| ≤ r} := by
  refine continuousOn_tsum (u := fun β => r ^ tot β * ‖u β‖) (fun β => ?_) (sum_size hr hu) fun β x hx => norm_term hx u β
  have : Continuous fun x : ι → ℝ => (∏ i, x i ^ β i) • u β := (continuous_finset_prod _ fun i _ => (continuous_apply i).pow _).smul continuous_const
  exact this.continuousOn

/-- A sum over all pairs is the sum over the totals of the pairs with that total. -/
theorem anti_sum {A E : Type*} [AddMonoid A] [HasAntidiagonal A] [NormedAddCommGroup E] (φ : A × A → E) (h : Summable φ) : ∑' β, ∑ p ∈ antidiagonal β, φ p = ∑' p, φ p := by
  conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← (sigmaAntidiagonalEquivProd (A := A)).tsum_eq φ]
  exact (((sigmaAntidiagonalEquivProd (A := A)).summable_iff.mpr h).tsum_sigma' fun n => (hasSum_fintype _).summable).symm

/-- **The function of a product** of a series of operators with a series is the operator applied to the vector. -/
theorem val_conv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {r : ℝ} (hr : 0 ≤ r) {g : (ι →₀ ℕ) → W →L[ℝ] W} {u : (ι →₀ ℕ) → W} (hg : size r g ≠ ⊤) (hu : size r u ≠ ⊤) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ r) :
    val (conv g u) x = val g x (val u x) := by
  have sg := sum_val hr hg hx
  have su := sum_val hr hu hx
  have ng : Summable fun γ => ‖mon x γ • g γ‖ := (sum_size hr hg).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term hx g)
  have nu : Summable fun δ => ‖mon x δ • u δ‖ := (sum_size hr hu).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term hx u)
  have sp : Summable fun p : (ι →₀ ℕ) × (ι →₀ ℕ) => (mon x p.1 • g p.1) (mon x p.2 • u p.2) :=
    Summable.of_norm_bounded (ng.mul_of_nonneg nu (fun _ => norm_nonneg _) fun _ => norm_nonneg _) fun p => ContinuousLinearMap.le_opNorm _ _
  unfold val
  calc ∑' β, mon x β • conv g u β = ∑' β, ∑ p ∈ antidiagonal β, (mon x p.1 • g p.1) (mon x p.2 • u p.2) := tsum_congr fun β => by
        rw [conv_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, mon_add, ContinuousLinearMap.smul_apply, map_smul, smul_smul]
    _ = ∑' p : (ι →₀ ℕ) × (ι →₀ ℕ), (mon x p.1 • g p.1) (mon x p.2 • u p.2) := anti_sum _ sp
    _ = ∑' γ, ∑' δ, (mon x γ • g γ) (mon x δ • u δ) := sp.tsum_prod' fun γ => ((mon x γ • g γ).hasSum su.hasSum).summable
    _ = ∑' γ, (mon x γ • g γ) (∑' δ, mon x δ • u δ) := tsum_congr fun γ => ((mon x γ • g γ).map_tsum su).symm
    _ = (∑' γ, mon x γ • g γ) (∑' δ, mon x δ • u δ) := ((ContinuousLinearMap.apply ℝ W (∑' δ, mon x δ • u δ)).map_tsum sg).symm

/-! ### Slopes -/

/-- The product of the powers of the coordinates other than `i`. -/
def off (i : ι) (x : ι → ℝ) (β : ι →₀ ℕ) : ℝ := ∏ j ∈ univ.erase i, x j ^ β j

/-- The slope of a product of powers along the direction `i`. -/
def dmon (i : ι) (x : ι → ℝ) (β : ι →₀ ℕ) : ℝ := β i * (x i ^ (β i - 1) * off i x β)

theorem mon_split (i : ι) (x : ι → ℝ) (β : ι →₀ ℕ) : mon x β = x i ^ β i * off i x β :=
  (Finset.mul_prod_erase univ (fun j => x j ^ β j) (mem_univ i)).symm

theorem off_along (i : ι) (x : ι → ℝ) (t : ℝ) (β : ι →₀ ℕ) : off i (x + t • along i) β = off i x β :=
  Finset.prod_congr rfl fun j hj => by rw [Pi.add_apply, Pi.smul_apply, along_other (Finset.ne_of_mem_erase hj), smul_zero, add_zero]

theorem off_succ (i : ι) (x : ι → ℝ) (β : ι →₀ ℕ) : off i x (β + Finsupp.single i 1) = off i x β :=
  Finset.prod_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Finset.ne_of_mem_erase hj).symm, add_zero]

theorem abs_off_le {x : ι → ℝ} {r : ℝ} (h : ∀ j, |x j| ≤ r) (i : ι) (β : ι →₀ ℕ) : |off i x β| ≤ r ^ rest i β := by
  unfold off rest
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) _

/-- One term of the slope of a series is a term of the series with the slope of the product of powers. -/
theorem D_term (i : ι) (u : (ι →₀ ℕ) → F) (x : ι → ℝ) (β : ι →₀ ℕ) : mon x β • D i u β = dmon i x (β + Finsupp.single i 1) • u (β + Finsupp.single i 1) := by
  rw [D_apply, smul_smul, dmon, mon_split i, off_succ]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem dmon_zero (i : ι) (u : (ι →₀ ℕ) → F) (x : ι → ℝ) (β : ι →₀ ℕ) (h : β ∉ Set.range fun γ : ι →₀ ℕ => γ + Finsupp.single i 1) : dmon i x β • u β = 0 := by
  have : β i = 0 := by
    by_contra h0
    refine h ⟨β - Finsupp.single i 1, tsub_add_cancel_of_le (Finsupp.le_def.mpr fun j => ?_)⟩
    rw [Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · exact Nat.zero_le _
  rw [dmon, this, Nat.cast_zero, zero_mul, zero_smul]

theorem val_D (i : ι) (u : (ι →₀ ℕ) → F) (x : ι → ℝ) : val (D i u) x = ∑' β, dmon i x β • u β := by
  have inj : Function.Injective fun β : ι →₀ ℕ => β + Finsupp.single i 1 := fun β γ h => add_right_cancel h
  unfold val
  rw [← inj.tsum_eq (f := fun β => dmon i x β • u β) fun β hβ => by_contra fun h => hβ (dmon_zero i u x β h)]
  exact tsum_congr fun β => D_term i u x β

/-- How far a power is from its straight line. -/
theorem tay {a t r : ℝ} (ha : |a| ≤ r) (hat : |a + t| ≤ r) (n : ℕ) : |(a + t) ^ (n + 1) - a ^ (n + 1) - t * ((n + 1) * a ^ n)| * r ≤ n * (n + 1) * r ^ n * t ^ 2 := by
  have hr : 0 ≤ r := (abs_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (a + t) ^ (n + 1 + 1) - a ^ (n + 1 + 1) - t * (((n + 1 : ℕ) + 1 : ℝ) * a ^ (n + 1)) = (n + 1) * a ^ n * t ^ 2 + (a + t) * ((a + t) ^ (n + 1) - a ^ (n + 1) - t * ((n + 1) * a ^ n)) := by push_cast; ring
    rw [e]
    have h1 : |((n : ℝ) + 1) * a ^ n * t ^ 2| ≤ (n + 1) * r ^ n * t ^ 2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), abs_of_nonneg (sq_nonneg t)]
      have := pow_le_pow_left₀ (abs_nonneg a) ha n
      gcongr
    have h2 : |(a + t) * ((a + t) ^ (n + 1) - a ^ (n + 1) - t * ((n + 1) * a ^ n))| * r ≤ r * (n * (n + 1) * r ^ n * t ^ 2) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul hat ih (by positivity) hr
    have p : 0 ≤ ((n : ℝ) + 1) * (r ^ (n + 1) * t ^ 2) := by positivity
    calc |((n : ℝ) + 1) * a ^ n * t ^ 2 + (a + t) * ((a + t) ^ (n + 1) - a ^ (n + 1) - t * ((n + 1) * a ^ n))| * r
        ≤ (|((n : ℝ) + 1) * a ^ n * t ^ 2| + |(a + t) * ((a + t) ^ (n + 1) - a ^ (n + 1) - t * ((n + 1) * a ^ n))|) * r := mul_le_mul_of_nonneg_right (abs_add_le _ _) hr
      _ = |((n : ℝ) + 1) * a ^ n * t ^ 2| * r + |(a + t) * ((a + t) ^ (n + 1) - a ^ (n + 1) - t * ((n + 1) * a ^ n))| * r := add_mul _ _ _
      _ ≤ (n + 1) * r ^ n * t ^ 2 * r + r * (n * (n + 1) * r ^ n * t ^ 2) := add_le_add (mul_le_mul_of_nonneg_right h1 hr) h2
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) * (r ^ (n + 1) * t ^ 2) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) * t ^ 2 := by push_cast; nlinarith

/-- How far a product of powers is from its straight line along the direction `i`. -/
theorem mon_tay {x : ι → ℝ} {r t : ℝ} (i : ι) (hx : ∀ j, |x j| ≤ r) (hxt : |x i + t| ≤ r) (β : ι →₀ ℕ) : |mon (x + t • along i) β - mon x β - t * dmon i x β| * r ^ 2 ≤ (β i : ℝ) ^ 2 * r ^ tot β * t ^ 2 := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hx i)
  have e0 : (x + t • along i) i = x i + t := by simp [along_self]
  rw [mon_split i, mon_split i x, off_along, dmon, e0]
  rcases Nat.eq_zero_or_pos (β i) with h | h
  · simp [h]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [tot_rest i β, hn, Nat.succ_sub_one]
    have e : (x i + t) ^ (n + 1) * off i x β - x i ^ (n + 1) * off i x β - t * (((n + 1 : ℕ) : ℝ) * (x i ^ n * off i x β)) = ((x i + t) ^ (n + 1) - x i ^ (n + 1) - t * ((n + 1) * x i ^ n)) * off i x β := by push_cast; ring
    rw [e, abs_mul]
    have h1 := tay (hx i) hxt n
    have h2 := abs_off_le hx i β
    have p : 0 ≤ ((n : ℝ) + 1) * (r ^ (n + 1 + rest i β) * t ^ 2) := by positivity
    calc |(x i + t) ^ (n + 1) - x i ^ (n + 1) - t * ((n + 1) * x i ^ n)| * |off i x β| * r ^ 2
        = (|(x i + t) ^ (n + 1) - x i ^ (n + 1) - t * ((n + 1) * x i ^ n)| * r) * (|off i x β| * r) := by ring
      _ ≤ (n * (n + 1) * r ^ n * t ^ 2) * (r ^ rest i β * r) := mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hr) (by positivity) (by positivity)
      _ = (n : ℝ) * ((n : ℝ) + 1) * (r ^ (n + 1 + rest i β) * t ^ 2) := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 * r ^ (n + 1 + rest i β) * t ^ 2 := by push_cast; nlinarith

theorem sq_pow {r ρ : ℝ} (hr : 0 ≤ r) (h : r < ρ) : ∃ c : ℝ, ∀ n : ℕ, (n : ℝ) ^ 2 * r ^ n ≤ c * ρ ^ n := by
  set m := (r + ρ) / 2 with hm
  have d1 : 0 < m - r := by linarith
  have d2 : 0 < ρ - m := by linarith
  have m0 : 0 ≤ m := by linarith
  refine ⟨m * ρ / ((m - r) * (ρ - m)), fun n => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 := pow_gap' hr (by linarith : r ≤ m) n
  have h2 := pow_gap' m0 (by linarith : m ≤ ρ) n
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p : 0 ≤ r ^ n * ((m - r) * (ρ - m)) := by positivity
  calc (n : ℝ) ^ 2 * r ^ n * ((m - r) * (ρ - m)) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * (r ^ n * ((m - r) * (ρ - m))) := by nlinarith
    _ = ((n : ℝ) + 1) * (ρ - m) * (((n : ℝ) + 1) * r ^ n * (m - r)) := by ring
    _ ≤ ((n : ℝ) + 1) * (ρ - m) * m ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = m * (((n : ℝ) + 1) * m ^ n * (ρ - m)) := by ring
    _ ≤ m * ρ ^ (n + 1) := mul_le_mul_of_nonneg_left h2 m0
    _ = m * ρ * ρ ^ n := by ring

/-- **The function of a series has a slope along each direction, and it is the function of the slope of the series.** This holds inside the cube of the radius. -/
theorem val_slope [CompleteSpace F] {ρ : ℝ} {u : (ι →₀ ℕ) → F} (hu : size ρ u ≠ ⊤) (i : ι) {x : ι → ℝ} (hx : ‖x‖ < ρ) : HasDerivAt (fun t : ℝ => val u (x + t • along i)) (val (D i u) x) 0 := by
  set r := (‖x‖ + ρ) / 2 with hr
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have r0 : 0 < r := by linarith
  have rρ : r < ρ := by linarith
  have xr : ∀ j, |x j| ≤ ‖x‖ := fun j => by simpa using norm_le_pi_norm x j
  have xr' : ∀ j, |x j| ≤ r := fun j => (xr j).trans (by linarith)
  obtain ⟨c, hc⟩ := sq_pow r0.le rρ
  have sC : Summable fun β : ι →₀ ℕ => (β i : ℝ) ^ 2 * r ^ tot β * ‖u β‖ := by
    refine ((sum_size (r0.le.trans rρ.le) hu).mul_left c).of_nonneg_of_le (fun β => by positivity) fun β => ?_
    have h1 : (β i : ℝ) ^ 2 ≤ (tot β : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_tot i β) 2
    calc (β i : ℝ) ^ 2 * r ^ tot β * ‖u β‖ ≤ (tot β : ℝ) ^ 2 * r ^ tot β * ‖u β‖ := by gcongr
      _ ≤ c * ρ ^ tot β * ‖u β‖ := mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
      _ = c * (ρ ^ tot β * ‖u β‖) := mul_assoc _ _ _
  have ur : size r u ≠ ⊤ := ne_top_of_le_ne_top hu (size_mono r0.le rρ.le u)
  have near : ∀ t : ℝ, |t| ≤ r - ‖x‖ → ∀ j, |(x + t • along i) j| ≤ r := fun t ht j => by
    by_cases h : j = i
    · subst h
      have : (x + t • along j) j = x j + t := by simp [along_self]
      rw [this]
      exact (abs_add_le _ _).trans (by linarith [xr j])
    · have : (x + t • along i) j = x j := by simp [along_other h]
      rw [this]
      exact xr' j
  have s0 := sum_val r0.le ur xr'
  have inj : Function.Injective fun β : ι →₀ ℕ => β + Finsupp.single i 1 := fun β γ h => add_right_cancel h
  have sd : Summable fun β => dmon i x β • u β := by
    refine (inj.summable_iff fun β hβ => dmon_zero i u x β hβ).mp ?_
    exact (sum_val r0.le (fin_D r0.le rρ i hu) xr').congr fun β => D_term i u x β
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound ((∑' β : ι →₀ ℕ, (β i : ℝ) ^ 2 * r ^ tot β * ‖u β‖) / r ^ 2) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (sub_pos.mpr (show ‖x‖ < r by linarith))] with t ht
  have ht' : |t| ≤ r - ‖x‖ := by simpa [Real.dist_eq] using ht
  have st := sum_val r0.le ur (near t ht')
  have e : val u (x + (0 + t) • along i) - val u (x + (0 : ℝ) • along i) - t • val (D i u) x = ∑' β, (mon (x + t • along i) β - mon x β - t * dmon i x β) • u β := by
    rw [val_D, zero_add, zero_smul, add_zero]
    unfold val
    rw [← sd.tsum_const_smul t, ← st.tsum_sub s0, ← (st.sub s0).tsum_sub (sd.const_smul t)]
    exact tsum_congr fun β => by rw [sub_smul, sub_smul, mul_smul]
  rw [e]
  have bd : ∀ β : ι →₀ ℕ, ‖(mon (x + t • along i) β - mon x β - t * dmon i x β) • u β‖ ≤ ((β i : ℝ) ^ 2 * r ^ tot β * ‖u β‖) * (t ^ 2 / r ^ 2) := fun β => by
    rw [norm_smul, Real.norm_eq_abs]
    have hxt : |x i + t| ≤ r := by
      have := near t ht' i
      simpa [along_self] using this
    have h1 := mon_tay i xr' hxt β
    have h2 : |mon (x + t • along i) β - mon x β - t * dmon i x β| ≤ (β i : ℝ) ^ 2 * r ^ tot β * t ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact h1
    calc |mon (x + t • along i) β - mon x β - t * dmon i x β| * ‖u β‖ ≤ ((β i : ℝ) ^ 2 * r ^ tot β * t ^ 2 / r ^ 2) * ‖u β‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := by ring
  calc ‖∑' β, (mon (x + t • along i) β - mon x β - t * dmon i x β) • u β‖ ≤ (∑' β : ι →₀ ℕ, (β i : ℝ) ^ 2 * r ^ tot β * ‖u β‖) * (t ^ 2 / r ^ 2) := tsum_of_norm_bounded (sC.hasSum.mul_right _) bd
    _ = (∑' β : ι →₀ ℕ, (β i : ℝ) ^ 2 * r ^ tot β * ‖u β‖) / r ^ 2 * ‖t ^ 2‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]; ring

#print axioms mon_add
#print axioms abs_mon_le
#print axioms sum_size
#print axioms norm_term
#print axioms sum_val
#print axioms size_add
#print axioms fin_add
#print axioms fin_sum
#print axioms fin_smul
#print axioms fin_neg
#print axioms tot_single
#print axioms le_tot
#print axioms pow_gap
#print axioms pow_gap'
#print axioms size_D
#print axioms fin_D
#print axioms fin_dd
#print axioms size_conv
#print axioms fin_conv
#print axioms val_add
#print axioms val_sum
#print axioms val_smul
#print axioms val_neg
#print axioms val_zero
#print axioms val_cont
#print axioms anti_sum
#print axioms val_conv
#print axioms mon_split
#print axioms off_along
#print axioms off_succ
#print axioms abs_off_le
#print axioms D_term
#print axioms dmon_zero
#print axioms val_D
#print axioms tay
#print axioms mon_tay
#print axioms sq_pow
#print axioms val_slope
end Seriesvalue
