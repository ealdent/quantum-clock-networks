import Smooth
import Equation

/- The energy of the waves as a state, and why its two parts cannot cancel. -/
namespace Level
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The energy U of the shape is smooth and has a lowest value. -/
structure Firm (w : World n V) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w.U
  one : ∀ x, 1 ≤ w.U x + C

/-- The energy U of the shape is smooth, and it is steep only where it is large. -/
structure Tame (w : World n V) (C G : ℝ) : Prop extends Firm w C where
  G0 : 0 ≤ G
  steep : ∀ j x, |tilt w.U (axis j) x| ≤ G * (w.U x + C)

/-- The energy of the shape, counted from -C, applied to a state. -/
noncomputable def high (w : World n V) (C : ℝ) (f : Shape n → V) (x : Shape n) : V := ((w.U x + C : ℝ) : ℂ) • f x
/-- The weight of the kinetic energy relative to that of the shape. -/
noncomputable def thin (w : World n V) (s : ℝ) : ℝ := w.c * s ^ (-(w.r + 2))
/-- Both energies of the waves, applied to a state. -/
noncomputable def level (w : World n V) (C s : ℝ) (f : Shape n → V) (x : Shape n) : V := high w C f x + ((thin w s : ℝ) : ℂ) • kin f x

variable {w : World n V} {C G : ℝ}

theorem thin0 {s : ℝ} (h : 0 < s) : 0 ≤ thin w s := mul_nonneg w.c0 (Real.rpow_nonneg h.le _)

theorem thin_b {s : ℝ} (h : 0 < s) : w.b₁ s = thin w s * w.b₂ s := by
  have : s ^ (-2 * w.q - 2) = s ^ (-(w.r + 2)) * s ^ (w.r - 2 * w.q) := by rw [← Real.rpow_add h]; ring_nf
  rw [World.b₁, World.b₂, thin, this]; ring

theorem high_smooth (T : Firm w C) {m : ℕ∞} {f : Shape n → V} (hf : ContDiff ℝ m f) : ContDiff ℝ m (high w C f) := by
  have hc : ContDiff ℝ m fun x => ((w.U x + C : ℝ) : ℂ) := ofRealCLM.contDiff.comp ((T.smooth.of_le (by exact_mod_cast le_top)).add contDiff_const)
  exact (ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂ hc hf

theorem high_bounded {f : Shape n → V} (h : HasCompactSupport f) : HasCompactSupport (high w C f) := h.mono fun x hx => by
  rw [Function.mem_support] at hx ⊢; intro z; exact hx (by simp only [high, z, smul_zero])

/-! ## Two energies that cannot cancel -/

theorem re_is (f g : States n V) : (inner ℂ f g).re = ∫ x, (inner ℂ (f x) (g x)).re := by
  rw [inner_is]; exact (integral_re (fits f g)).symm

theorem re_fits (f g : States n V) : Integrable fun x => (inner ℂ (f x) (g x)).re := (fits f g).re

/-- The slope of the energy of the shape. -/
theorem dir_high (T : Firm w C) {f : Shape n → V} (hf : ContDiff ℝ 1 f) (e x : Shape n) : dir e (high w C f) x = high w C (dir e f) x + ((tilt w.U e x : ℝ) : ℂ) • f x := by
  have hU : ContDiff ℝ 1 w.U := T.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have d1 := along (high_smooth (m := 1) T hf) e x
  have dU := ((along hU e x).add_const C).ofReal_comp
  have d2 := dU.smul (along hf e x)
  have u := HasDerivAt.unique d1 d2
  simp only [zero_smul, add_zero] at u
  show fderiv ℝ (high w C f) x e = _
  rw [u]; rfl

theorem low_norm (T : Firm w C) {f : Shape n → V} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) : ‖pack f‖ ≤ ‖pack (high w C f)‖ := norm_mono fun x => by
  rw [pack_at hf.continuous cf, pack_at (high_smooth (m := 2) T hf).continuous (high_bounded cf), high, norm_smul, norm_real, Real.norm_of_nonneg (by linarith [T.one x])]
  exact le_mul_of_one_le_left (norm_nonneg _) (T.one x)

/-- **The two energies can only cancel a little.** Their product is negative at
    most in proportion to the energy of the shape alone. -/
theorem apart (T : Tame w C G) {f : Shape n → V} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) :
    -(n * G ^ 2 / 4 * ‖pack (high w C f)‖ ^ 2) ≤ (inner ℂ (pack (kin f)) (pack (high w C f))).re := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hh := high_smooth (m := 2) T.toFirm hf
  have ch : HasCompactSupport (high w C f) := high_bounded cf
  have one : ∀ j, -(G ^ 2 / 4 * (inner ℂ (pack f) (pack (high w C f))).re) ≤ (inner ℂ (pack (dir (axis j) f)) (pack (dir (axis j) (high w C f)))).re := fun j => by
    rw [re_is, re_is, ← integral_const_mul, ← integral_neg]
    refine integral_mono ((re_fits _ _).const_mul _).neg (re_fits _ _) fun x => ?_
    simp only
    rw [pack_at hf.continuous cf, pack_at hh.continuous ch, pack_at (dir_cont hf1 _) (dir_bounded cf _), pack_at (dir_cont (hh.of_le (by norm_num)) _) (dir_bounded ch _), dir_high T.toFirm hf1]
    have u := T.one x
    have t := T.steep j x
    simp only [high, inner_add_right, inner_smul_right, add_re, re_ofReal_mul]
    have n1 : (inner ℂ (f x) (f x)).re = ‖f x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (f x)
    have n2 : (inner ℂ (dir (axis j) f x) (dir (axis j) f x)).re = ‖dir (axis j) f x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (dir (axis j) f x)
    rw [n1, n2]
    have m := (abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (dir (axis j) f x) (f x))
    have k : |tilt w.U (axis j) x * (inner ℂ (dir (axis j) f x) (f x)).re| ≤ G * (w.U x + C) * (‖dir (axis j) f x‖ * ‖f x‖) := by
      rw [abs_mul]; exact mul_le_mul t m (abs_nonneg _) (mul_nonneg T.G0 (by linarith))
    have k' := (abs_le.mp k).1
    have sq := mul_nonneg (by linarith : 0 ≤ w.U x + C) (sq_nonneg (‖dir (axis j) f x‖ - G / 2 * ‖f x‖))
    nlinarith
  have up : (inner ℂ (pack f) (pack (high w C f))).re ≤ ‖pack (high w C f)‖ ^ 2 := by
    refine ((le_abs_self _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _))).trans ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (low_norm T.toFirm hf cf) (norm_nonneg _)
  have sum : (inner ℂ (pack (kin f)) (pack (high w C f))).re = ∑ j, (inner ℂ (pack (dir (axis j) f)) (pack (dir (axis j) (high w C f)))).re := by
    rw [← kin_sym hf cf hh ch, kin_with hf cf hh ch, Complex.re_sum]
  rw [sum]
  calc -(n * G ^ 2 / 4 * ‖pack (high w C f)‖ ^ 2) = ∑ _j : Fin n, -(G ^ 2 / 4 * ‖pack (high w C f)‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ G ^ 2 / 4)
        linarith [one j]

/-- What this gives for two states K and P. -/
theorem split {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {K P : F} {γ : ℝ} (h : -(γ * ‖P‖ ^ 2) ≤ (inner ℂ K P).re) (g : γ ≤ 1 / 4) :
    ‖K‖ ≤ ‖P + K‖ ∧ ‖P‖ ^ 2 ≤ 2 * ‖P + K‖ ^ 2 := by
  have e : ‖P + K‖ ^ 2 = ‖P‖ ^ 2 + 2 * (inner ℂ K P).re + ‖K‖ ^ 2 := by
    have s : (inner ℂ P K).re = (inner ℂ K P).re := inner_re_symm (𝕜 := ℂ) P K
    rw [← s]; exact norm_add_sq (𝕜 := ℂ) P K
  have := mul_le_mul_of_nonneg_right g (sq_nonneg ‖P‖)
  have k0 := sq_nonneg ‖K‖
  have p0 := sq_nonneg ‖P‖
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith), by nlinarith⟩

/-! ## The level of a state -/

theorem kin_top {f : Shape n → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (kin f) :=
  (ContDiff.sum fun j _ => dir_smooth_top (dir_smooth_top hf (axis j)) (axis j)).neg

theorem top_two {f : Shape n → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

theorem level_top (T : Firm w C) {s : ℝ} {f : Shape n → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (level w C s f) :=
  (high_smooth (m := ⊤) T hf).add ((kin_top hf).const_smul _)

theorem level_bounded {s : ℝ} {f : Shape n → V} (cf : HasCompactSupport f) : HasCompactSupport (level w C s f) :=
  (high_bounded cf).add ((kin_bounded cf).comp_left (g := fun v => ((thin w s : ℝ) : ℂ) • v) (smul_zero _))

theorem level_pack (T : Firm w C) {s : ℝ} {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    pack (level w C s f) = pack (high w C f) + ((thin w s : ℝ) : ℂ) • pack (kin f) := by
  ext x
  rw [add_at, smul_at, pack_at (level_top T hf).continuous (level_bounded cf), pack_at (high_smooth (m := ⊤) T hf).continuous (high_bounded cf), pack_at (kin_cont (top_two hf)) (kin_bounded cf)]
  rfl

/-- **Each part is bounded by the whole**, as soon as the kinetic energy is thin. -/
theorem parts (T : Tame w C G) {s : ℝ} (s0 : 0 < s) (g : n * G ^ 2 / 4 * thin w s ≤ 1 / 4) {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    -(n * G ^ 2 / 4 * thin w s * ‖pack (high w C f)‖ ^ 2) ≤ (inner ℂ (((thin w s : ℝ) : ℂ) • pack (kin f)) (pack (high w C f))).re ∧
    ‖((thin w s : ℝ) : ℂ) • pack (kin f)‖ ≤ ‖pack (level w C s f)‖ ∧ ‖pack (high w C f)‖ ^ 2 ≤ 2 * ‖pack (level w C s f)‖ ^ 2 := by
  have h : -(n * G ^ 2 / 4 * thin w s * ‖pack (high w C f)‖ ^ 2) ≤ (inner ℂ (((thin w s : ℝ) : ℂ) • pack (kin f)) (pack (high w C f))).re := by
    rw [inner_smul_left, conj_ofReal, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (apart T (top_two hf) cf) (thin0 (w := w) s0)
    linarith
  rw [level_pack T.toFirm hf cf]
  exact ⟨h, split h g⟩

/-! ## The constraint and the level can be exchanged -/

theorem kin_map (L : V →L[ℂ] V) {f : Shape n → V} (hf : ContDiff ℝ 2 f) (x : Shape n) : kin (fun x => L (f x)) x = L (kin f x) := by
  have d : ∀ {f : Shape n → V}, ContDiff ℝ 1 f → ∀ e, dir e (fun x => L (f x)) = fun x => L (dir e f x) := fun {f} hf e => by
    funext x
    have := ((L.restrictScalars ℝ).hasFDerivAt.comp x (hf.differentiable le_rfl x).hasFDerivAt).fderiv
    show fderiv ℝ (fun x => L (f x)) x e = _
    rw [show (fun x => L (f x)) = (L.restrictScalars ℝ) ∘ f from rfl, this]; rfl
  simp only [kin, map_neg, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [d (hf.of_le (by norm_num)), d (dir_smooth hf _)]

theorem kin_lin {f g : Shape n → V} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (a b : ℂ) (x : Shape n) : kin (fun x => a • f x + b • g x) x = a • kin f x + b • kin g x := by
  rw [kin_add (hf.const_smul a) hg, Equation.kin_scale hf]

/-- The energies of the constraint and the level can be exchanged. -/
theorem push_level (T : Firm w C) {f : ℝ → Shape n → V} {s : ℝ} (s0 : 0 < s) (hf : ContDiff ℝ ∞ (f s)) (x : Shape n) :
    w.push (fun s => level w C s (f s)) s x = level w C s (w.push f s) x := by
  have hk := top_two (kin_top hf)
  have hU : ContDiff ℝ 2 fun x => ((w.U x : ℝ) : ℂ) • f s x := factor (m := 2) (ofRealCLM.contDiff.comp (T.smooth.of_le (WithTop.coe_le_coe.mpr le_top))) (top_two hf)
  have hH : ContDiff ℝ 2 fun x => w.H (f s x) := (w.H.restrictScalars ℝ).contDiff.comp (top_two hf)
  have e1 : kin (level w C s (f s)) x = kin (fun x => ((w.U x : ℝ) : ℂ) • f s x) x + (C : ℂ) • kin (f s) x + ((thin w s : ℝ) : ℂ) • kin (kin (f s)) x := by
    have : level w C s (f s) = fun x => (fun x => ((w.U x : ℝ) : ℂ) • f s x + (C : ℂ) • f s x) x + ((thin w s : ℝ) : ℂ) • kin (f s) x := by
      funext x; simp only [level, high]; push_cast; module
    rw [this, kin_add (hU.add ((top_two hf).const_smul _)) hk, kin_add hU (top_two hf)]
  have e2 : kin (w.push f s) x = ((w.b₁ s : ℝ) : ℂ) • kin (kin (f s)) x + ((w.b₂ s : ℝ) : ℂ) • kin (fun x => ((w.U x : ℝ) : ℂ) • f s x) x + ((w.b₃ s : ℝ) : ℂ) • w.H (kin (f s) x) := by
    have : w.push f s = fun x => (fun x => ((w.b₁ s : ℝ) : ℂ) • kin (f s) x + ((w.b₂ s : ℝ) : ℂ) • (((w.U x : ℝ) : ℂ) • f s x)) x + ((w.b₃ s : ℝ) : ℂ) • w.H (f s x) := by
      funext x; simp only [World.push]; push_cast; module
    rw [this, kin_add ((hk.const_smul _).add (hU.const_smul _)) hH, kin_lin hk hU, kin_map _ (top_two hf)]
  rw [World.push, e1]
  show _ = high w C (w.push f s) x + ((thin w s : ℝ) : ℂ) • kin (w.push f s) x
  rw [e2, high, World.push]
  simp only [level, high, map_add, map_smul]
  rw [thin_b s0]
  push_cast
  module

#print axioms apart
#print axioms parts
#print axioms push_level
end Level
