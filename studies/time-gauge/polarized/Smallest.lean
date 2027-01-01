import Total

/- **The smallest step of time.** The total energy of the waves and all clocks takes a piece out of the full angle far away, and never more than the full angle. So the operator for the angle that is left lies between zero and one. This operator drives everything, if the time is counted far away. It follows that nothing in this universe can change fast: a state needs at least the time `π`, in units of `4 G ħ`, to become a state that can be told apart from it with certainty. This holds for all clocks together, however they are built. -/
namespace Smallest
open Swaps Mirror Weave Entries Shift Glide Evolve Faithful Applied Clocks Proper Capped
open scoped InnerProductSpace ComplexConjugate

section part
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator that is a part of the whole: all its values lie between zero and one. -/
def Part (A : H →L[ℂ] H) : Prop := IsSelfAdjoint A ∧ ‖A - (1 / 2 : ℂ) • 1‖ ≤ 1 / 2

omit [CompleteSpace H] in
theorem square (v : H) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

omit [CompleteSpace H] in
/-- A bound on the mean values of a symmetric operator is a bound on the operator. -/
theorem means_bound {B : H →L[ℂ] H} (hB : (B : H →ₗ[ℂ] H).IsSymmetric) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ x, |(⟪x, B x⟫_ℂ).re| ≤ C * ‖x‖ ^ 2) : ‖B‖ ≤ C := by
  have two : ∀ x y, 4 * (⟪y, B x⟫_ℂ).re ≤ C * (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := fun x y => by
    have a := (abs_le.mp (h (x + y))).2
    have b := (abs_le.mp (h (x - y))).1
    have p := parallelogram_law_with_norm ℂ x y
    have s : (⟪x, B y⟫_ℂ).re = (⟪y, B x⟫_ℂ).re := by
      have := hB x y
      rw [ContinuousLinearMap.coe_coe] at this
      rw [← this, ← inner_conj_symm, Complex.conj_re]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re, s] at a b
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun x => ?_
  by_cases z : B x = 0
  · rw [z, norm_zero]; positivity
  have n : 0 < ‖B x‖ := norm_pos_iff.mpr z
  have x0 : 0 < ‖x‖ := norm_pos_iff.mpr fun e => z (by rw [e, map_zero])
  have w := two x (((‖x‖ / ‖B x‖ : ℝ) : ℂ) • B x)
  rw [inner_smul_left, square, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ n.ne', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at w
  have e : ‖x‖ / ‖B x‖ * ‖B x‖ ^ 2 = ‖x‖ * ‖B x‖ := by field_simp
  rw [e] at w
  nlinarith

theorem part_of {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : ∀ x, 0 ≤ (⟪x, A x⟫_ℂ).re) (h1 : ∀ x, (⟪x, A x⟫_ℂ).re ≤ ‖x‖ ^ 2) : Part A := by
  have s : IsSelfAdjoint (A - (1 / 2 : ℂ) • 1) := hA.sub (by rw [IsSelfAdjoint, star_smul, star_one]; congr 1; simp)
  refine ⟨hA, means_bound s.isSymmetric (by norm_num) fun x => ?_⟩
  have e : (⟪x, (A - (1 / 2 : ℂ) • 1) x⟫_ℂ).re = (⟪x, A x⟫_ℂ).re - 1 / 2 * ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right, square, Complex.sub_re]
    congr 1
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e, abs_le]
  constructor <;> linarith [h0 x, h1 x]

/-- The values of such an operator lie between zero and one. -/
theorem Part.values {A : H →L[ℂ] H} (h : Part A) {z : ℂ} (hz : z ∈ spectrum ℂ A) : z = z.re ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
  have e := h.1.mem_spectrum_eq_re hz
  have r : z - 1 / 2 ∈ spectrum ℂ (A - (1 / 2 : ℂ) • 1) := by
    have a := (spectrum.add_mem_add_iff (R := ℂ) (r := z) (s := -(1 / 2 : ℂ)) (a := A)).mpr hz
    have b : algebraMap ℂ (H →L[ℂ] H) (-(1 / 2)) + A = A - (1 / 2 : ℂ) • 1 := by rw [Algebra.algebraMap_eq_smul_one, neg_smul]; abel
    rwa [b, ← sub_eq_add_neg] at a
  have n : ‖z - 1 / 2‖ ≤ 1 / 2 := (spectrum.norm_le_norm_mul_of_mem r).trans ((mul_le_mul h.2 ContinuousLinearMap.norm_id_le (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  have m := abs_le.mp ((Complex.abs_re_le_norm _).trans n)
  have k : (z - 1 / 2).re = z.re - 1 / 2 := by rw [Complex.sub_re]; norm_num
  rw [k] at m
  exact ⟨e, by linarith [m.1], by linarith [m.2]⟩

theorem exp_continuous_map {α : Type*} [TopologicalSpace α] [CompactSpace α] (f : C(α, ℂ)) : NormedSpace.exp ℂ f = (⟨fun a => Complex.exp (f a), Complex.continuous_exp.comp f.continuous⟩ : C(α, ℂ)) := by
  ext a
  have h := NormedSpace.expSeries_summable (𝕂 := ℂ) f
  show _ = Complex.exp (f a)
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum, NormedSpace.exp_eq_tsum]
  have h' : Summable fun n : ℕ => ((n.factorial : ℂ))⁻¹ • f ^ n := by simpa only [NormedSpace.expSeries_apply_eq] using h
  show (∑' n : ℕ, ((n.factorial : ℂ))⁻¹ • f ^ n) a = _
  rw [← ContinuousMap.tsum_apply h' a]
  rfl

open scoped ContinuousFunctionalCalculus in
/-- The exponential series of an operator is the function `exp` of the operator. -/
theorem exp_is {A : H →L[ℂ] H} (h : IsStarNormal A) : cfc Complex.exp A = NormedSpace.exp ℂ A := by
  conv_rhs => rw [← cfc_id ℂ A h, cfc_apply id A h]
  have k := (cfcHom_isClosedEmbedding (R := ℂ) (show IsStarNormal A from h)).continuous
  have _ : ContinuousOn Complex.exp (spectrum ℂ A) := Complex.continuous_exp.continuousOn
  rw [← NormedSpace.map_exp ℂ _ k, cfc_apply Complex.exp A h, exp_continuous_map]
  rfl

/-- The motion that such an operator drives, as a function of the operator. -/
theorem drive_is {A : H →L[ℂ] H} (h : Part A) (θ : ℝ) : drive θ A = cfc (fun z : ℂ => Complex.exp (-(θ : ℂ) * Complex.I * z)) A := by
  have n : IsStarNormal A := h.1.isStarNormal
  rw [drive, ← exp_is (by infer_instance), ← cfc_comp_smul (-(θ : ℂ) * Complex.I) Complex.exp A]
  rfl

/-- **Nothing changes fast.** After the time `θ` a state still has at least the overlap `cos (θ / 2)` with itself. -/
theorem slow {A : H →L[ℂ] H} (h : Part A) {θ : ℝ} (hθ : |θ| ≤ Real.pi) (x : H) : Real.cos (θ / 2) * ‖x‖ ^ 2 ≤ ‖⟪x, drive θ A x⟫_ℂ‖ := by
  have n : IsStarNormal A := h.1.isStarNormal
  let c := Real.cos (θ / 2)
  let C : H →L[ℂ] H := cfc (fun z : ℂ => ((Real.cos (θ * (z.re - 1 / 2)) : ℝ) : ℂ)) A
  have near : ‖C - (((1 + c) / 2 : ℝ) : ℂ) • 1‖ ≤ (1 - c) / 2 := by
    have e : C - (((1 + c) / 2 : ℝ) : ℂ) • 1 = cfc (fun z : ℂ => ((Real.cos (θ * (z.re - 1 / 2)) : ℝ) : ℂ) - (((1 + c) / 2 : ℝ) : ℂ)) A := by
      rw [cfc_sub _ _ A (by fun_prop) (by fun_prop), cfc_const _ A, Algebra.algebraMap_eq_smul_one]
    rw [e]
    refine norm_cfc_le (by linarith [Real.cos_le_one (θ / 2)]) fun z hz => ?_
    obtain ⟨-, a, b⟩ := h.values hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have w : |θ * (z.re - 1 / 2)| ≤ |θ / 2| := by
      rw [abs_mul, abs_div, abs_two, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have w' : c ≤ Real.cos (θ * (z.re - 1 / 2)) := by
      show Real.cos (θ / 2) ≤ _
      rw [← Real.cos_abs (θ / 2), ← Real.cos_abs (θ * _)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ w
      rw [abs_div, abs_two]
      linarith [Real.pi_pos]
    constructor <;> linarith [Real.cos_le_one (θ * (z.re - 1 / 2))]
  have twist : Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A = cfc (fun z : ℂ => Complex.exp (((-(θ * (z.re - 1 / 2)) : ℝ) : ℂ) * Complex.I)) A := by
    rw [drive_is h, ← cfc_smul (Complex.exp ((θ / 2 : ℝ) * Complex.I)) (fun z : ℂ => Complex.exp (-(θ : ℂ) * Complex.I * z)) A (by fun_prop)]
    refine cfc_congr fun z hz => ?_
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    congr 1
    conv_lhs => rw [(h.values hz).1]
    push_cast
    ring
  have sum : Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A + star (Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A) = (2 : ℂ) • C := by
    rw [twist, ← cfc_star, ← cfc_add (a := A) (fun z : ℂ => Complex.exp (((-(θ * (z.re - 1 / 2)) : ℝ) : ℂ) * Complex.I)) (fun z : ℂ => star (Complex.exp (((-(θ * (z.re - 1 / 2)) : ℝ) : ℂ) * Complex.I))) (by fun_prop) (by fun_prop), ← cfc_smul (2 : ℂ) (fun z : ℂ => ((Real.cos (θ * (z.re - 1 / 2)) : ℝ) : ℂ)) A (by fun_prop)]
    refine cfc_congr fun z _ => ?_
    show Complex.exp _ + conj (Complex.exp _) = (2 : ℂ) * _
    rw [Complex.add_conj, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    push_cast
    ring
  have re : (⟪x, Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A x⟫_ℂ).re = (⟪x, C x⟫_ℂ).re := by
    change (⟪x, (Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A) x⟫_ℂ).re = _
    generalize Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A = D at sum
    have a : ⟪x, (D + star D) x⟫_ℂ = ⟪x, ((2 : ℂ) • C) x⟫_ℂ := by rw [sum]
    rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (D x) x, Complex.add_conj, ContinuousLinearMap.smul_apply, inner_smul_right] at a
    have b := congrArg Complex.re a
    rw [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at b
    linarith
  have low : c * ‖x‖ ^ 2 ≤ (⟪x, C x⟫_ℂ).re := by
    have a := (C - (((1 + c) / 2 : ℝ) : ℂ) • 1).le_of_opNorm_le near x
    have b := (abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) x _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg x))))).1
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right, square, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at b
    nlinarith
  calc c * ‖x‖ ^ 2 ≤ _ := low
    _ = _ := re.symm
    _ ≤ ‖⟪x, Complex.exp ((θ / 2 : ℝ) * Complex.I) • drive θ A x⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = _ := by rw [inner_smul_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Only the time between two moments counts. -/
theorem between {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (s t : ℝ) (x : H) : ⟪drive s A x, drive t A x⟫_ℂ = ⟪x, drive (t - s) A x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
  change ⟪x, (star (drive s A) * drive t A) x⟫_ℂ = _
  congr 2
  rw [drive, NormedSpace.star_exp, drive_skew hA, drive, ← NormedSpace.exp_add_of_commute ((((Commute.refl A).smul_left _).smul_right _).neg_left), drive]
  congr 1
  rw [← neg_smul, ← add_smul]
  congr 1
  push_cast
  ring

/-- **Two moments that can be told apart with certainty are at least `π` apart.** -/
theorem apart {A : H →L[ℂ] H} (h : Part A) {x : H} (x0 : x ≠ 0) {s t : ℝ} (o : ⟪drive s A x, drive t A x⟫_ℂ = 0) : Real.pi ≤ |t - s| := by
  by_contra lt
  push_neg at lt
  have b := slow h lt.le x
  rw [← between h.1, o, norm_zero] at b
  have c : 0 < Real.cos ((t - s) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp lt).1], by linarith [(abs_lt.mp lt).2]⟩
  exact absurd b (not_le.mpr (mul_pos c (pow_pos (norm_pos_iff.mpr x0) 2)))

/-- **How many moments there are.** If `n + 1` moments in a row can all be told apart with certainty, the last one is at least `n π` after the first one. -/
theorem moments {A : H →L[ℂ] H} (h : Part A) {x : H} (x0 : x ≠ 0) (t : ℕ → ℝ) (up : ∀ k, t k ≤ t (k + 1)) (o : ∀ k, ⟪drive (t k) A x, drive (t (k + 1)) A x⟫_ℂ = 0) (n : ℕ) : n * Real.pi ≤ t n - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := apart h x0 (o n)
    rw [abs_of_nonneg (sub_nonneg.mpr (up n))] at a
    push_cast
    linarith
end part

section many
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {L : Type*} [Fintype L]

/-- If a map takes one operator to another one, it takes the first exponential to the second one. -/
theorem exp_through {P : V →L[ℂ] W} {A : V →L[ℂ] V} {B : W →L[ℂ] W} (h : ∀ x, P (A x) = B (P x)) (x : V) : P (NormedSpace.exp ℂ A x) = NormedSpace.exp ℂ B (P x) := by
  have pw : ∀ (n : ℕ) x, P ((A ^ n) x) = (B ^ n) (P x) := fun n => by
    induction n with
    | zero => exact fun x => rfl
    | succ n ih => exact fun x => by rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih, h]
  have a := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL (ContinuousLinearMap.apply ℂ V x)).mapL P
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL (ContinuousLinearMap.apply ℂ W (P x))
  refine a.unique (b.congr_fun ?_)
  intro n
  show P (((n.factorial : ℂ)⁻¹ • A ^ n) x) = ((n.factorial : ℂ)⁻¹ • B ^ n) (P x)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, pw]

/-- Several operators next to each other, one for each value of the energies of the clocks. -/
noncomputable def many (A : L → V →L[ℂ] V) : (PiLp 2 fun _ : L => V) →L[ℂ] PiLp 2 fun _ : L => V :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : L => V).symm : (L → V) →L[ℂ] PiLp 2 fun _ : L => V) ∘L (ContinuousLinearMap.pi fun l => A l ∘L ContinuousLinearMap.proj l) ∘L (PiLp.continuousLinearEquiv 2 ℂ fun _ : L => V : (PiLp 2 fun _ : L => V) →L[ℂ] L → V)

omit [CompleteSpace V] in
theorem many_at (A : L → V →L[ℂ] V) (Ψ : PiLp 2 fun _ : L => V) (l : L) : many A Ψ l = A l (Ψ l) := rfl

theorem many_drive (A : L → V →L[ℂ] V) (θ : ℝ) (Ψ : PiLp 2 fun _ : L => V) (l : L) : drive θ (many A) Ψ l = drive θ (A l) (Ψ l) :=
  exp_through (P := (PiLp.proj 2 (fun _ : L => V) l : (PiLp 2 fun _ : L => V) →L[ℂ] V)) (fun _ => rfl) Ψ

theorem many_part {A : L → V →L[ℂ] V} (hA : ∀ l, IsSelfAdjoint (A l)) (h0 : ∀ l x, 0 ≤ (⟪x, A l x⟫_ℂ).re) (h1 : ∀ l x, (⟪x, A l x⟫_ℂ).re ≤ ‖x‖ ^ 2) : Part (many A) := by
  refine part_of (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun Ψ Φ => ?_) (fun Ψ => ?_) fun Ψ => ?_
  · show ⟪many A Ψ, Φ⟫_ℂ = ⟪Ψ, many A Φ⟫_ℂ
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ => (hA l).isSymmetric (Ψ l) (Φ l)
  · rw [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun l _ => h0 l (Ψ l)
  · rw [PiLp.inner_apply, Complex.re_sum, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun l _ => h1 l (Ψ l)
end many

section whole
variable {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {L : Type*} [Fintype L]

/-- The square root of the factor `e ^ (-E)`, by which the waves make the angle smaller. -/
noncomputable def half : Space →L[ℂ] Space := damp (1 / 2) (by norm_num)

theorem half_inner (x y : Space) : ⟪half x, y⟫_ℂ = ⟪x, half y⟫_ℂ := damp_inner _ x y

theorem half_short (x : Space) : ‖half x‖ ≤ ‖x‖ := Deficit.damp_short _ x

theorem half_empty : half (into empty) = into empty := by rw [half, damp_into]; exact congrArg into (move_vac _)

/-- What is left inside the factors of the waves. -/
noncomputable def rest (a : ℝ) (e : Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : Space →L[ℂ] Space := ((1 - a : ℝ) : ℂ) • 1 - Total.load hb e N Λ Q ρ c

/-- **The angle that is left far away**, as an operator of the waves, for clocks with fixed energies. The clock on the axis takes the part `a`. The clock at the distance `ρ j` takes `e j` times the rate of time at its place. The waves take their part by the factor `e ^ (-E)`, one half of it on each side, so that the result is symmetric. -/
noncomputable def left (a : ℝ) (e : Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : Space →L[ℂ] Space := half ∘L rest hb a e N Λ Q ρ c ∘L half

theorem left_self (a : ℝ) (e : Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : IsSelfAdjoint (left hb a e N Λ Q ρ c) := by
  have s : IsSelfAdjoint (rest hb a e N Λ Q ρ c) := (IsSelfAdjoint.smul (show IsSelfAdjoint ((1 - a : ℝ) : ℂ) from Complex.conj_ofReal _) (IsSelfAdjoint.one _)).sub (Total.load_self hb e N Λ Q ρ c)
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_
  show ⟪half (rest hb a e N Λ Q ρ c (half x)), y⟫_ℂ = ⟪x, half (rest hb a e N Λ Q ρ c (half y))⟫_ℂ
  rw [half_inner, ← half_inner x]
  exact s.isSymmetric _ _

theorem left_mean (a : ℝ) (e : Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) (x : Space) : (⟪x, left hb a e N Λ Q ρ c x⟫_ℂ).re = (1 - a) * ‖half x‖ ^ 2 - ∑ j, e j * (⟪half x, pointer hb N Λ Q (ρ j) c (half x)⟫_ℂ).re := by
  show (⟪x, half (rest hb a e N Λ Q ρ c (half x))⟫_ℂ).re = _
  rw [← half_inner]
  generalize half x = y
  rw [rest, ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right, square, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, Total.load, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

/-- An operator that is cut off at zero has no mean value below zero, and none above the upper cut. -/
theorem cap_mean {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Q : ℝ} (Q0 : 0 ≤ Q) (R : H →L[ℂ] H) (x : H) : 0 ≤ (⟪x, cap Q R x⟫_ℂ).re ∧ (⟪x, cap Q R x⟫_ℂ).re ≤ Q * ‖x‖ ^ 2 := by
  constructor
  · by_cases n : IsStarNormal R
    · let B : H →L[ℂ] H := cfc (fun z : ℂ => ((√(clip Q z.re) : ℝ) : ℂ)) R
      have cB : Continuous fun z : ℂ => ((√(clip Q z.re) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((clip_flows Q).comp Complex.continuous_re))
      have sB : star B = B := by
        rw [← cfc_star]
        exact congrArg (fun f => cfc f _) (funext fun z => Complex.conj_ofReal _)
      have e : cap Q R = B * B := by
        rw [cap, apply, ← cfc_mul _ _ R cB.continuousOn cB.continuousOn]
        refine congrArg (fun f => cfc f _) (funext fun z => ?_)
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (clip_in Q0 _).1]
      have s : ⟪x, B (B x)⟫_ℂ = ⟪B x, B x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        congr 1
        exact congrArg (fun A : H →L[ℂ] H => A x) sB
      rw [e, ContinuousLinearMap.mul_apply, s, square, Complex.ofReal_re]
      positivity
    · rw [cap, apply, cfc_apply_of_not_predicate R n, ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re]
  · refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖x‖ * ‖cap Q R x‖ ≤ ‖x‖ * (Q * ‖x‖) := mul_le_mul_of_nonneg_left ((cap Q R).le_of_opNorm_le (cap_le Q0 R) x) (norm_nonneg _)
      _ = Q * ‖x‖ ^ 2 := by ring

variable {Q : ℝ} (Q0 : 0 ≤ Q) {a : L → ℝ} {e : L → Fin m → ℝ} (a0 : ∀ l, 0 ≤ a l) (e0 : ∀ l j, 0 ≤ e l j) (room : ∀ l, a l + ∑ j, e l j * Q ≤ 1)
include Q0 a0 e0 room

/-- **The clocks and the waves together never take more than the full angle.** The operator for the angle that is left has all its values between zero and one. The clocks may have any energies, as long as they leave room. -/
theorem left_part (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : Part (many fun l => left hb (a l) (e l) N Λ Q ρ c) := by
  refine many_part (fun l => left_self hb (a l) (e l) N Λ Q ρ c) (fun l x => ?_) fun l x => ?_
  · rw [left_mean]
    generalize half x = y
    have t : ∑ j, e l j * (⟪y, pointer hb N Λ Q (ρ j) c y⟫_ℂ).re ≤ (∑ j, e l j * Q) * ‖y‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (cap_mean Q0 _ y).2 (e0 l j)).trans_eq (mul_assoc _ _ _).symm
    nlinarith [room l, sq_nonneg ‖y‖]
  · rw [left_mean]
    have s := pow_le_pow_left₀ (norm_nonneg _) (half_short x) 2
    have t : 0 ≤ ∑ j, e l j * (⟪half x, pointer hb N Λ Q (ρ j) c (half x)⟫_ℂ).re := Finset.sum_nonneg fun j _ => mul_nonneg (e0 l j) (cap_mean Q0 _ _).1
    nlinarith [a0 l, sq_nonneg ‖half x‖]

/-- **The smallest step of time for waves with clocks.** Take any clocks at rest at any places, and any state of the waves and all these clocks. If the state at one moment can be told apart with certainty from the state at another one, by any measurement on the whole, then the moments are at least `π` apart, in units of `4 G ħ`. -/
theorem finest (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (c : ℝ) {Ψ : World L} (Ψ0 : Ψ ≠ 0) {s t : ℝ} (o : ⟪drive s (many fun l => left hb (a l) (e l) N Λ Q ρ c) Ψ, drive t (many fun l => left hb (a l) (e l) N Λ Q ρ c) Ψ⟫_ℂ = 0) : Real.pi ≤ |t - s| :=
  apart (left_part hb Q0 a0 e0 room N Λ ρ c) Ψ0 o

/-- **The number of moments.** If all the clocks together tell `n + 1` moments apart, each one from the next one with certainty, at least the time `n π` has passed. -/
theorem counted (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (c : ℝ) {Ψ : World L} (Ψ0 : Ψ ≠ 0) {t : ℕ → ℝ} (up : ∀ k, t k ≤ t (k + 1)) (o : ∀ k, ⟪drive (t k) (many fun l => left hb (a l) (e l) N Λ Q ρ c) Ψ, drive (t (k + 1)) (many fun l => left hb (a l) (e l) N Λ Q ρ c) Ψ⟫_ℂ = 0) (n : ℕ) : n * Real.pi ≤ t n - t 0 :=
  moments (left_part hb Q0 a0 e0 room N Λ ρ c) Ψ0 t up o n
end whole

/-- **The smallest step is reached.** A clock on the axis with two energies, one that takes nothing and one that takes the full angle, in a space without waves: after the time `π` its state can be told apart from the first one with certainty. -/
theorem reached {b : ℝ} (hb : 1 / 2 < b) (N : ℕ) (Λ Q : ℝ) (ρ : Fin 0 → ℝ) (c : ℝ) : ⟪beside Superposed.start (into empty), drive Real.pi (many fun l : Bool => left hb (if l then 1 else 0) (fun j => j.elim0) N Λ Q ρ c) (beside Superposed.start (into empty))⟫_ℂ = 0 := by
  let r : Bool → ℝ := fun l => if l then 0 else 1
  let A : Bool → Space →L[ℂ] Space := fun l => left hb (if l then 1 else 0) (fun j => j.elim0) N Λ Q ρ c
  have one : ∀ l, A l (into empty) = (r l : ℂ) • into empty := fun l => by
    show half (rest hb (if l then 1 else 0) (fun j => j.elim0) N Λ Q ρ c (half (into empty))) = _
    rw [half_empty, rest, Total.load, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.one_apply, half_empty]
    congr 2
    cases l <;> norm_num [r]
  have go : ∀ l, drive Real.pi (A l) (into empty) = Complex.exp (-(Real.pi : ℂ) * Complex.I * r l) • into empty := fun l => by
    have h := drive_near (left_self hb (if l then 1 else 0) (fun j => j.elim0) N Λ Q ρ c) Real.pi (r l) (into empty)
    rw [show left hb (if l then 1 else 0) (fun j => j.elim0) N Λ Q ρ c = A l from rfl, one, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have part : ∀ l, ⟪beside Superposed.start (into empty) l, drive Real.pi (many A) (beside Superposed.start (into empty)) l⟫_ℂ = Complex.exp (-(Real.pi : ℂ) * Complex.I * r l) * ⟪beside Superposed.start (into empty) l, beside Superposed.start (into empty) l⟫_ℂ := fun l => by
    rw [many_drive]
    show ⟪Superposed.start l • into empty, drive Real.pi (A l) (Superposed.start l • into empty)⟫_ℂ = _ * ⟪Superposed.start l • into empty, Superposed.start l • into empty⟫_ℂ
    rw [map_smul, go, smul_comm, inner_smul_right]
  show ⟪beside Superposed.start (into empty), drive Real.pi (many A) (beside Superposed.start (into empty))⟫_ℂ = 0
  rw [PiLp.inner_apply, Fintype.sum_bool, part, part]
  show Complex.exp (-(Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) * ⟪Superposed.start true • into empty, Superposed.start true • into empty⟫_ℂ + Complex.exp (-(Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) * ⟪Superposed.start false • into empty, Superposed.start false • into empty⟫_ℂ = 0
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  show 1 * ⟪Superposed.start true • into empty, Superposed.start true • into empty⟫_ℂ + (-1)⁻¹ * ⟪Superposed.start true • into empty, Superposed.start true • into empty⟫_ℂ = 0
  ring

#print axioms square
#print axioms means_bound
#print axioms part_of
#print axioms Part.values
#print axioms exp_continuous_map
#print axioms exp_is
#print axioms drive_is
#print axioms slow
#print axioms between
#print axioms apart
#print axioms moments
#print axioms exp_through
#print axioms many_at
#print axioms many_drive
#print axioms many_part
#print axioms half_inner
#print axioms half_short
#print axioms half_empty
#print axioms left_self
#print axioms left_mean
#print axioms cap_mean
#print axioms left_part
#print axioms finest
#print axioms counted
#print axioms reached
end Smallest
