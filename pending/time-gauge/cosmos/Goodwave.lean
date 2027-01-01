import Movingwave
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- **The packet is narrow, so its errors are small.**

The packet has the width `1 / √K`. **What is proved.** The packet times the power `n` of the distance from its middle is at most a number times `1 / √K ^ n` times a slightly wider packet (`wave_le`). Whatever is zero near the middle is therefore smaller than every power (`off_small`), and so the cut adds nothing at any order (`edge_small`, `fringe_le`). -/
namespace Goodwave
open MeasureTheory Set Topology Function Manyheavy Movingwave

variable {ι : Type*} [Fintype ι]

/-- How strongly the wave is held near its middle. -/
noncomputable def grip (N : ι → ι → ℂ) (x : ι → ℝ) : ℝ := -∑ i, x i * (bend N x i).im

theorem far_nonneg (x : ι → ℝ) : 0 ≤ far x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The size of the phase factor. -/
theorem exp_norm (K A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ‖Complex.exp (-(Complex.I * K * phase A p N x))‖ = Real.exp (-(K / 2 * grip N x)) := by
  rw [Complex.norm_exp]
  congr 1
  have im : (phase A p N x).im = 1 / 2 * ∑ i, x i * (bend N x i).im := by
    rw [phase, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.im_sum]
    have a : ∀ i, ((p i : ℂ) * x i).im = 0 := fun i => by rw [← Complex.ofReal_mul, Complex.ofReal_im]
    have b : (1 / 2 * ∑ i, (x i : ℂ) * bend N x i) = ((1 / 2 : ℝ) : ℂ) * ∑ i, (x i : ℂ) * bend N x i := by push_cast; ring
    have d : ∀ i, ((x i : ℂ) * bend N x i).im = x i * (bend N x i).im := fun i => Complex.im_ofReal_mul _ _
    rw [b, Complex.im_ofReal_mul, Complex.im_sum]
    simp only [a, d, Finset.sum_const_zero, zero_add]
  have re : (-(Complex.I * K * phase A p N x)).re = K * (phase A p N x).im := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [re, im, grip]
  ring

/-- One distance is at most the whole distance. -/
theorem one_le (x : ι → ℝ) (i : ι) : |x i| ≤ √(far x) := Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem bend_le {N : ι → ι → ℂ} {b : ℝ} (hb : ∀ i j, ‖N i j‖ ≤ b) (x : ι → ℝ) (i : ι) : ‖bend N x i‖ ≤ Fintype.card ι * b * √(far x) := by
  have each : ∀ j ∈ Finset.univ, ‖N i j * x j‖ ≤ b * √(far x) := fun j _ => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hb i j) (one_le x j) (norm_nonneg _) ((norm_nonneg _).trans (hb i j))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum each)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Every power of the distance is small against the wave.** -/
theorem powers (n : ℕ) (w : ℝ) : w ^ n * Real.exp (-w ^ 2) ≤ 1 + n.factorial := by
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have E0 := Real.exp_pos (w ^ 2)
  have one : 1 ≤ Real.exp (w ^ 2) := Real.one_le_exp (sq_nonneg w)
  have a := Real.pow_div_factorial_le_exp (w ^ 2) (sq_nonneg w) n
  rw [div_le_iff₀ f0, ← pow_mul, mul_comm 2 n, pow_mul] at a
  have b : w ^ n ≤ 1 + (w ^ n) ^ 2 := by nlinarith [sq_nonneg (w ^ n - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ E0]
  nlinarith

/-- **The same with the width of the wave.** Each power of the distance from the middle gives one factor `1 / √K`. A quarter of the exponent is kept. -/
theorem power_width (n : ℕ) {K m g r : ℝ} (K0 : 0 < K) (m0 : 0 < m) (r0 : 0 ≤ r) (held : m * r ≤ g) : Real.exp (-(K / 2 * g)) * √r ^ n ≤ (1 + n.factorial) * (2 / √m) ^ n / √K ^ n * Real.exp (-(K / 4 * g)) := by
  have rK := Real.sqrt_pos.mpr K0
  have rm := Real.sqrt_pos.mpr m0
  have half : Real.exp (-(K / 2 * g)) ≤ Real.exp (-(√K * √m / 2 * √r) ^ 2) * Real.exp (-(K / 4 * g)) := by
    rw [← Real.exp_add, Real.exp_le_exp, mul_pow, div_pow, mul_pow, Real.sq_sqrt K0.le, Real.sq_sqrt m0.le, Real.sq_sqrt r0]
    nlinarith
  have p := powers n (√K * √m / 2 * √r)
  have e : √r ^ n = (2 / √m) ^ n / √K ^ n * (√K * √m / 2 * √r) ^ n := by
    rw [← div_pow, ← mul_pow]
    congr 1
    field_simp
  calc Real.exp (-(K / 2 * g)) * √r ^ n ≤ Real.exp (-(√K * √m / 2 * √r) ^ 2) * Real.exp (-(K / 4 * g)) * √r ^ n := mul_le_mul_of_nonneg_right half (by positivity)
    _ = (2 / √m) ^ n / √K ^ n * ((√K * √m / 2 * √r) ^ n * Real.exp (-(√K * √m / 2 * √r) ^ 2)) * Real.exp (-(K / 4 * g)) := by
      rw [e]
      ring
    _ ≤ (2 / √m) ^ n / √K ^ n * (1 + n.factorial) * Real.exp (-(K / 4 * g)) := by gcongr
    _ = _ := by ring

/-- **The wave times any power of the distance** is small against the wave itself. -/
theorem wave_le (n : ℕ) {K R m : ℝ} (K0 : 0 < K) (m0 : 0 < m) {c : ℂ} {A : ℝ} {p : ι → ℝ} {N : ι → ι → ℂ} {x : ι → ℝ} (held : m * far x ≤ grip N x) :
    ‖wave K R c A p N x‖ * √(far x) ^ n ≤ (1 + n.factorial) * (2 / √m) ^ n / √K ^ n * (‖c‖ * Real.exp (-(K / 4 * grip N x))) := by
  have l := (cut_le R (far x)).1
  rw [wave, norm_mul, norm_mul, exp_norm, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ‖c‖ * (Real.exp (-(K / 2 * grip N x)) * 1) * √(far x) ^ n := by gcongr
    _ = ‖c‖ * (Real.exp (-(K / 2 * grip N x)) * √(far x) ^ n) := by ring
    _ ≤ ‖c‖ * ((1 + n.factorial) * (2 / √m) ^ n / √K ^ n * Real.exp (-(K / 4 * grip N x))) := mul_le_mul_of_nonneg_left (power_width n K0 m0 (far_nonneg x) held) (norm_nonneg _)
    _ = _ := by ring

/-- What the slopes of the cut add to what the wave does not follow. -/
noncomputable def edge (K R : ℝ) (η : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ℂ :=
  2 * (cut₁ R (far x) : ℂ) * ∑ i, (η i : ℂ) * x i * bend N x i + Complex.I / (2 * K) * ∑ i, (η i : ℂ) * (4 * (cut₂ R (far x) : ℂ) * (x i : ℂ) ^ 2 + 2 * (cut₁ R (far x) : ℂ))

/-- The size of it. -/
noncomputable def edges (R b : ℝ) (η : ι → ℝ) : ℝ := 36 * (∑ i, |η i|) * (Fintype.card ι * b) + 594 * (∑ i, |η i|) / R ^ 2

theorem edge_le {K R b : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) {η : ι → ℝ} {N : ι → ι → ℂ} (b0 : 0 ≤ b) (hb : ∀ i j, ‖N i j‖ ≤ b) {x : ι → ℝ} (inside : far x ≤ R ^ 2) : ‖edge K R η N x‖ ≤ edges R b η := by
  have K0 : 0 < K := by linarith
  have e0 : 0 ≤ ∑ i, |η i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have r0 := far_nonneg x
  obtain ⟨-, l1, l2⟩ := cut_le R (far x)
  obtain ⟨u, hu⟩ : ∃ u, u = √(far x) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
  have u2 : u ^ 2 = far x := by rw [hu]; exact Real.sq_sqrt r0
  have xle : ∀ i, |x i| ≤ u := fun i => by rw [hu]; exact one_le x i
  have t2 : ‖2 * (cut₁ R (far x) : ℂ) * ∑ i, (η i : ℂ) * x i * bend N x i‖ ≤ 2 * (18 / R ^ 2) * ((∑ i, |η i|) * (Fintype.card ι * b) * u ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat]
    refine mul_le_mul (mul_le_mul_of_nonneg_left l1 (by norm_num)) ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ |η i| * u * (Fintype.card ι * b * u) := mul_le_mul (mul_le_mul_of_nonneg_left (xle i) (abs_nonneg _)) (by rw [hu]; exact bend_le hb x i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t3 : ‖Complex.I / (2 * K) * ∑ i, (η i : ℂ) * (4 * (cut₂ R (far x) : ℂ) * (x i : ℂ) ^ 2 + 2 * (cut₁ R (far x) : ℂ))‖ ≤ 1 / 2 * ((∑ i, |η i|) * (4 * (288 / R ^ 4) * u ^ 2 + 2 * (18 / R ^ 2))) := by
    have : ‖Complex.I / (2 * K)‖ ≤ 1 / 2 := by
      have e : ‖Complex.I / (2 * K)‖ = 1 / (2 * K) := by simp [abs_of_pos K0]
      rw [e]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [norm_mul]
    refine mul_le_mul this ?_ (norm_nonneg _) (by norm_num)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left l2 (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (xle i) 2) (by positivity) (by positivity)
    · rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left l1 (by norm_num)
  rw [edge]
  refine (norm_add_le _ _).trans ((add_le_add t2 t3).trans ?_)
  rw [u2, edges]
  have nb : 0 ≤ (∑ i, |η i|) * (Fintype.card ι * b) := by positivity
  calc _ ≤ 2 * (18 / R ^ 2) * ((∑ i, |η i|) * (Fintype.card ι * b) * R ^ 2) + 1 / 2 * ((∑ i, |η i|) * (4 * (288 / R ^ 4) * R ^ 2 + 2 * (18 / R ^ 2))) := by gcongr
    _ = _ := by field_simp; ring

/-- **What is zero near the middle is small at any order.** Where it is not zero, the distance is at least `R / √2`, and there the wave is small against itself with any power of `1 / √K`. -/
theorem off_small (n : ℕ) {K R m D : ℝ} (K0 : 0 < K) (R0 : 0 < R) (m0 : 0 < m) {c e : ℂ} {A : ℝ} {p : ι → ℝ} {N : ι → ι → ℂ} {x : ι → ℝ} (held : m * far x ≤ grip N x) (D0 : 0 ≤ D)
    (near : far x ≤ R ^ 2 / 2 → e = 0) (out : R ^ 2 ≤ far x → e = 0) (size : far x ≤ R ^ 2 → ‖e‖ ≤ D) :
    ‖c * (Complex.exp (-(Complex.I * K * phase A p N x)) * e)‖ ≤ D * (√2 / R) ^ n * ((1 + n.factorial) * (2 / √m) ^ n / √K ^ n) * (‖c‖ * Real.exp (-(K / 4 * grip N x))) := by
  have rK := Real.sqrt_pos.mpr K0
  have rm := Real.sqrt_pos.mpr m0
  have positive : 0 ≤ D * (√2 / R) ^ n * ((1 + n.factorial) * (2 / √m) ^ n / √K ^ n) * (‖c‖ * Real.exp (-(K / 4 * grip N x))) := by positivity
  have nothing : e = 0 → ‖c * (Complex.exp (-(Complex.I * K * phase A p N x)) * e)‖ ≤ D * (√2 / R) ^ n * ((1 + n.factorial) * (2 / √m) ^ n / √K ^ n) * (‖c‖ * Real.exp (-(K / 4 * grip N x))) := fun z => by
    rw [z, mul_zero, mul_zero, norm_zero]
    exact positive
  rcases le_total (far x) (R ^ 2 / 2) with h | off
  · exact nothing (near h)
  rcases le_total (R ^ 2) (far x) with h | inside
  · exact nothing (out h)
  have big : 1 ≤ (√2 / R) ^ n * √(far x) ^ n := by
    rw [← mul_pow]
    refine one_le_pow₀ ?_
    have : R ≤ √2 * √(far x) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ R0]
    linarith
  rw [norm_mul, norm_mul, exp_norm]
  calc ‖c‖ * (Real.exp (-(K / 2 * grip N x)) * ‖e‖) ≤ ‖c‖ * (Real.exp (-(K / 2 * grip N x)) * (D * ((√2 / R) ^ n * √(far x) ^ n))) := by
        have : ‖e‖ ≤ D * ((√2 / R) ^ n * √(far x) ^ n) := (size inside).trans (le_mul_of_one_le_right D0 big)
        gcongr
    _ = D * (√2 / R) ^ n * ‖c‖ * (Real.exp (-(K / 2 * grip N x)) * √(far x) ^ n) := by ring
    _ ≤ D * (√2 / R) ^ n * ‖c‖ * ((1 + n.factorial) * (2 / √m) ^ n / √K ^ n * Real.exp (-(K / 4 * grip N x))) := mul_le_mul_of_nonneg_left (power_width n K0 m0 (far_nonneg x) held) (by positivity)
    _ = _ := by ring

/-- **The cut changes nothing at any order.** -/
theorem edge_small (n : ℕ) {K R m b : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) (m0 : 0 < m) {c : ℂ} {A : ℝ} {η p : ι → ℝ} {N : ι → ι → ℂ} (b0 : 0 ≤ b) (hb : ∀ i j, ‖N i j‖ ≤ b) {x : ι → ℝ} (held : m * far x ≤ grip N x) :
    ‖c * (Complex.exp (-(Complex.I * K * phase A p N x)) * edge K R η N x)‖ ≤ edges R b η * (√2 / R) ^ n * ((1 + n.factorial) * (2 / √m) ^ n / √K ^ n) * (‖c‖ * Real.exp (-(K / 4 * grip N x))) := by
  have e0 : 0 ≤ ∑ i, |η i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine off_small n (by linarith) R0 m0 held (by unfold edges; positivity) (fun h => ?_) (fun h => ?_) fun h => edge_le K1 R0 b0 hb h
  · obtain ⟨-, z₁, z₂⟩ := cut_near R0 h
    rw [edge, z₁, z₂]
    simp
  · obtain ⟨-, z₁, z₂⟩ := cut_far R0 h
    rw [edge, z₁, z₂]
    simp

/-- What the slopes of the cut add to the second slopes of the wave. -/
noncomputable def fringe (K R : ℝ) (η p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : ℂ :=
  -(4 * Complex.I * K * (cut₁ R (far x) : ℂ) * (∑ i, (η i : ℂ) * p i * x i + ∑ i, (η i : ℂ) * x i * bend N x i)) + ∑ i, (η i : ℂ) * (4 * (cut₂ R (far x) : ℂ) * (x i : ℂ) ^ 2 + 2 * (cut₁ R (far x) : ℂ))

/-- The size of it. -/
noncomputable def fringes (R b P : ℝ) (η : ι → ℝ) : ℝ := (∑ i, |η i|) * (72 * (P / R + Fintype.card ι * b) + 1188 / R ^ 2)

theorem fringe_le {K R b P : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) {η p : ι → ℝ} {N : ι → ι → ℂ} (b0 : 0 ≤ b) (hb : ∀ i j, ‖N i j‖ ≤ b) (P0 : 0 ≤ P) (hP : ∀ i, |p i| ≤ P) {x : ι → ℝ} (inside : far x ≤ R ^ 2) : ‖fringe K R η p N x‖ ≤ K * fringes R b P η := by
  have K0 : 0 < K := by linarith
  have e0 : 0 ≤ ∑ i, |η i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have r0 := far_nonneg x
  obtain ⟨-, l1, l2⟩ := cut_le R (far x)
  have uR : √(far x) ≤ R := by rw [← Real.sqrt_sq R0.le]; exact Real.sqrt_le_sqrt inside
  have xle : ∀ i, |x i| ≤ R := fun i => (one_le x i).trans uR
  have sum : ‖∑ i, (η i : ℂ) * p i * x i + ∑ i, (η i : ℂ) * x i * bend N x i‖ ≤ (∑ i, |η i|) * (P * R + R * (Fintype.card ι * b * R)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have e : (η i : ℂ) * p i * x i + η i * x i * bend N x i = η i * (p i * x i + x i * bend N x i) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hP i) (xle i) (abs_nonneg _) P0
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (xle i) ((bend_le hb x i).trans (mul_le_mul_of_nonneg_left uR (by positivity))) (norm_nonneg _) R0.le
  have t1 : ‖-(4 * Complex.I * K * (cut₁ R (far x) : ℂ) * (∑ i, (η i : ℂ) * p i * x i + ∑ i, (η i : ℂ) * x i * bend N x i))‖ ≤ 4 * K * (18 / R ^ 2) * ((∑ i, |η i|) * (P * R + R * (Fintype.card ι * b * R))) := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖4 * Complex.I * (K : ℂ)‖ = 4 * K := by simp [abs_of_pos K0]
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left l1 (by positivity)) sum (norm_nonneg _) (by positivity)
  have t2 : ‖∑ i, (η i : ℂ) * (4 * (cut₂ R (far x) : ℂ) * (x i : ℂ) ^ 2 + 2 * (cut₁ R (far x) : ℂ))‖ ≤ (∑ i, |η i|) * (4 * (288 / R ^ 4) * R ^ 2 + 2 * (18 / R ^ 2)) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left l2 (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (xle i) 2) (by positivity) (by positivity)
    · rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left l1 (by norm_num)
  rw [fringe]
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have e1 : 4 * K * (18 / R ^ 2) * ((∑ i, |η i|) * (P * R + R * (Fintype.card ι * b * R))) = K * ((∑ i, |η i|) * (72 * (P / R + Fintype.card ι * b))) := by field_simp; ring
  have e2 : (∑ i, |η i|) * (4 * (288 / R ^ 4) * R ^ 2 + 2 * (18 / R ^ 2)) = (∑ i, |η i|) * (1188 / R ^ 2) := by field_simp; ring
  rw [e1, e2, fringes, mul_add (∑ i, |η i|), mul_add K]
  have : 0 ≤ (∑ i, |η i|) * (1188 / R ^ 2) := by positivity
  nlinarith

#print axioms far_nonneg
#print axioms exp_norm
#print axioms one_le
#print axioms bend_le
#print axioms powers
#print axioms power_width
#print axioms wave_le
#print axioms edge_le
#print axioms off_small
#print axioms edge_small
#print axioms fringe_le
end Goodwave
