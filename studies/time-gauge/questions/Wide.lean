import Vast
import Mathlib.MeasureTheory.Function.L2Space

/- The theorem `vast` for the equation of relativity. The states are now all continuous functions of the momenta with a finite length. The energy operator multiplies by `f`, and its domain is as large as it can be. So the
   rest may have infinitely many states. -/
namespace Wide
open MeasureTheory Filter Kasner Typical Untold Departs Carried
open scoped InnerProductSpace Topology ComplexConjugate

section space
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

def waves (μ : Measure X) : Submodule ℂ (X → ℂ) where
  carrier := {x | Continuous x ∧ MemLp x 2 μ}
  zero_mem' := ⟨continuous_const, MemLp.zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' z _ h := ⟨h.1.const_smul z, h.2.const_smul z⟩

def All (μ : Measure X) : Type _ := waves μ
instance : AddCommGroup (All μ) := inferInstanceAs (AddCommGroup (waves μ))
instance : Module ℂ (All μ) := inferInstanceAs (Module ℂ (waves μ))
instance : CoeFun (All μ) fun _ => X → ℂ := ⟨fun x => x.1⟩

theorem ext {x y : All μ} (h : ∀ p, x p = y p) : x = y := Subtype.ext (funext h)
theorem add_at (x y : All μ) (p : X) : (x + y) p = x p + y p := rfl
theorem sub_at (x y : All μ) (p : X) : (x - y) p = x p - y p := rfl
theorem smul_at (z : ℂ) (x : All μ) (p : X) : (z • x) p = z * x p := rfl

theorem whole (x y : All μ) : Integrable (fun p => conj (x p) * y p) μ := by
  have : MemLp (fun p => conj (x p)) 2 μ := (memLp_congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable x.2.2.1) x.2.2.1 (Eventually.of_forall fun p => by simp)).mpr x.2.2
  exact this.integrable_mul y.2.2

theorem whole_sq (x : All μ) : Integrable (fun p => ‖x p‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm x.2.2.1).mp x.2.2

noncomputable instance core [BorelSpace X] [μ.IsOpenPosMeasure] : InnerProductSpace.Core ℂ (All μ) where
  inner x y := ∫ p, conj (x p) * y p ∂μ
  conj_inner_symm x y := by
    show conj (∫ p, conj (y p) * x p ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp [mul_comm])
  re_inner_nonneg x := by
    have : ∀ p, conj (x p) * x p = ((‖x p‖ ^ 2 : ℝ) : ℂ) := fun p => by rw [Complex.conj_mul']; norm_cast
    show 0 ≤ RCLike.re (∫ p, conj (x p) * x p ∂μ)
    simp only [this]
    rw [integral_complex_ofReal]
    exact integral_nonneg fun p => by positivity
  add_left x y z := by
    show ∫ p, conj (x p + y p) * z p ∂μ = _
    rw [← integral_add (whole x z) (whole y z)]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp [add_mul])
  smul_left x y r := by
    show ∫ p, conj (r * x p) * y p ∂μ = conj r * ∫ p, conj (x p) * y p ∂μ
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp [mul_assoc])
  definite x h := by
    have e : ∀ p, conj (x p) * x p = ((‖x p‖ ^ 2 : ℝ) : ℂ) := fun p => by rw [Complex.conj_mul']; norm_cast
    change ∫ p, conj (x p) * x p ∂μ = 0 at h
    simp only [e] at h
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h
    have z := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) (whole_sq x)).mp h
    have z' := ((x.2.1.norm.pow 2).ae_eq_iff_eq μ continuous_const).mp z
    exact ext fun p => norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp (congrFun z' p))

variable [BorelSpace X] [μ.IsOpenPosMeasure]

noncomputable instance : NormedAddCommGroup (All μ) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
noncomputable instance : InnerProductSpace ℂ (All μ) := InnerProductSpace.ofCore core

theorem inner_eq (x y : All μ) : ⟪x, y⟫_ℂ = ∫ p, conj (x p) * y p ∂μ := rfl

theorem sq (x : All μ) : ‖x‖ ^ 2 = ∫ p, ‖x p‖ ^ 2 ∂μ := by
  have : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∫ p, ‖x p‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have a : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← a, inner_eq, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp [Complex.conj_mul'])
  exact_mod_cast this

/-- States that vanish at almost every place in the limit, and stay below a bound, vanish. -/
theorem lim {T : Type*} {l : Filter T} [l.IsCountablyGenerated] {y : T → All μ} {b : X → ℝ} (ib : Integrable b μ) (le : ∀ t p, ‖y t p‖ ^ 2 ≤ b p) (pt : ∀ᵐ p ∂μ, Tendsto (fun t => y t p) l (𝓝 0)) : Tendsto y l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : Tendsto (fun t => ‖y t‖ ^ 2) l (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    simp only [sq]
    refine tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall fun t => (whole_sq (y t)).aestronglyMeasurable) (Eventually.of_forall fun t => Eventually.of_forall fun p => ?_) ib ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact le t p
    · filter_upwards [pt] with p hp
      simpa using hp.norm.pow 2
  simpa using this.sqrt

/-- A bounded function of the momenta as an operator. -/
def mul {g : X → ℂ} (c : Continuous g) {C : ℝ} (hg : ∀ p, ‖g p‖ ≤ C) (x : All μ) : All μ :=
  ⟨fun p => g p * x p, c.mul x.2.1, x.2.2.of_le_mul (c.aestronglyMeasurable.mul x.2.2.1) (Eventually.of_forall fun p => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg p) (norm_nonneg _))⟩

omit [μ.IsOpenPosMeasure] in
theorem mul_at {g : X → ℂ} (c : Continuous g) {C : ℝ} (hg : ∀ p, ‖g p‖ ≤ C) (x : All μ) (p : X) : mul c hg x p = g p * x p := rfl

variable {f : X → ℝ} (c : Continuous f)

noncomputable def flow (t : ℝ) : All μ →ₗᵢ[ℂ] All μ :=
  LinearMap.isometryOfInner { toFun := mul (g := fun p => phase (t * f p)) (phase_cont.comp (continuous_const.mul c)) (fun _ => (phase_norm _).le), map_add' := fun _ _ => ext fun _ => mul_add _ _ _, map_smul' := fun _ _ => ext fun _ => mul_left_comm _ _ _ } fun x y => by
    rw [inner_eq, inner_eq]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show conj (phase (t * f p) * x p) * (phase (t * f p) * y p) = conj (x p) * y p
    rw [map_mul]
    linear_combination (conj (x p) * y p) * phase_conj (t * f p)

theorem flow_at (t : ℝ) (x : All μ) (p : X) : flow c t x p = phase (t * f p) * x p := rfl

/-- The domain of the energy operator: all states for which `f x` has a finite length. -/
def Dom (μ : Measure X) [μ.IsOpenPosMeasure] (f : X → ℝ) : Submodule ℂ (All μ) where
  carrier := {x | MemLp (fun p => (f p : ℂ) * x p) 2 μ}
  zero_mem' := by
    have : (fun p => (f p : ℂ) * (0 : All μ) p) = fun _ => 0 := funext fun _ => mul_zero _
    show MemLp _ 2 μ
    rw [this]; exact MemLp.zero
  add_mem' {x y} hx hy := by
    have : (fun p => (f p : ℂ) * (x + y) p) = (fun p => (f p : ℂ) * x p) + fun p => (f p : ℂ) * y p := funext fun p => mul_add _ _ _
    show MemLp _ 2 μ
    rw [this]; exact hx.add hy
  smul_mem' z x hx := by
    have : (fun p => (f p : ℂ) * (z • x) p) = z • fun p => (f p : ℂ) * x p := funext fun p => mul_left_comm _ _ _
    show MemLp _ 2 μ
    rw [this]; exact hx.const_smul z

noncomputable abbrev inc (μ : Measure X) [μ.IsOpenPosMeasure] (f : X → ℝ) : Dom μ f →ₗᵢ[ℂ] All μ := (Dom μ f).subtypeₗᵢ

def energy : Dom μ f →ₗ[ℂ] All μ where
  toFun x := ⟨fun p => f p * x.1 p, (Complex.continuous_ofReal.comp c).mul x.1.2.1, x.2⟩
  map_add' _ _ := ext fun _ => mul_add _ _ _
  map_smul' _ _ := ext fun _ => mul_left_comm _ _ _

theorem energy_at (x : Dom μ f) (p : X) : energy c x p = f p * x.1 p := rfl

/-- A bounded function does not lead out of the domain. -/
def keep {g : X → ℂ} (cg : Continuous g) {C : ℝ} (hg : ∀ p, ‖g p‖ ≤ C) (x : Dom μ f) : Dom μ f := ⟨mul cg hg x.1, by
  have : (fun p => (f p : ℂ) * mul cg hg x.1 p) = fun p => g p * ((f p : ℂ) * x.1 p) := funext fun p => mul_left_comm _ _ _
  show MemLp _ 2 μ
  rw [this]
  exact (mul cg hg (energy c x)).2.2⟩

noncomputable def move (t : ℝ) (x : Dom μ f) : Dom μ f := keep c (g := fun p => phase (t * f p)) (phase_cont.comp (continuous_const.mul c)) (fun _ => (phase_norm _).le) x

theorem world {ψ : Dom μ f →ₗ[ℂ] ℂ} (on : ∀ x : Dom μ f, (∀ p, f p = 0 → x.1 p = 0) → ψ x = 0) : World (flow c) (inc μ f) (move c) (energy c) ψ where
  none x := ext fun p => by rw [flow_at, zero_mul, phase_zero, one_mul]
  add s t x := ext fun p => by rw [flow_at, flow_at, flow_at, add_mul, phase_add, mul_assoc]
  cont x := by
    refine continuous_iff_continuousAt.mpr fun t => tendsto_sub_nhds_zero_iff.mp ?_
    refine lim (b := fun p => 4 * ‖x p‖ ^ 2) ((whole_sq x).const_mul 4) (fun s p => ?_) (Eventually.of_forall fun p => ?_)
    · rw [sub_at, flow_at, flow_at, ← sub_mul, norm_mul, mul_pow]
      have : ‖phase (s * f p) - phase (t * f p)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [phase_norm, phase_norm]; norm_num)
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (phase (s * f p) - phase (t * f p))]) (by positivity)
    · have h : Continuous fun s => (flow c s x - flow c t x) p := by
        show Continuous fun s => phase (s * f p) * x p - phase (t * f p) * x p
        exact ((phase_cont.comp (continuous_id.mul continuous_const)).mul continuous_const).sub continuous_const
      have := h.tendsto t
      rwa [sub_self] at this
  energy x := by
    show HasDerivAt (fun t => flow c t x.1) (-Complex.I • energy c x) 0
    have at_p : ∀ (t : ℝ) p, ((t : ℂ)⁻¹ • (flow c t x.1 - flow c 0 x.1 - (t - 0) • (-Complex.I • energy c x))) p = (t : ℂ)⁻¹ * ((phase (t * f p) - 1 - -Complex.I * ((t * f p : ℝ) : ℂ)) * x.1 p) := fun t p => by
      rw [smul_at, sub_at, sub_at, flow_at, flow_at, zero_mul, phase_zero, sub_zero]
      show _ * (_ - _ - ((t : ℂ)) * (-Complex.I * (f p * x.1 p))) = _
      push_cast; ring
    have key : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (flow c t x.1 - flow c 0 x.1 - (t - 0) • (-Complex.I • energy c x))) (𝓝 0) (𝓝 0) := by
      refine lim (b := fun p => 25 * ‖energy c x p‖ ^ 2) ((whole_sq (energy c x)).const_mul 25) (fun t p => ?_) (Eventually.of_forall fun p => ?_)
      · rw [at_p]
        show _ ≤ 25 * ‖(f p : ℂ) * x.1 p‖ ^ 2
        by_cases t0 : t = 0
        · rw [t0]; simp; positivity
        have a : ‖phase (t * f p) - 1 - -Complex.I * ((t * f p : ℝ) : ℂ)‖ ≤ 5 * |t * f p| := by
          refine (norm_sub_le _ _).trans ?_
          have := phase_one (t * f p)
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
        have b : ‖(t : ℂ)⁻¹ * ((phase (t * f p) - 1 - -Complex.I * ((t * f p : ℝ) : ℂ)) * x.1 p)‖ ≤ 5 * ‖(f p : ℂ) * x.1 p‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr t0)]
          rw [abs_mul] at a
          calc _ ≤ 5 * (|t| * |f p|) * ‖x.1 p‖ := mul_le_mul_of_nonneg_right a (norm_nonneg _)
            _ = _ := by ring
        calc _ ≤ (5 * ‖(f p : ℂ) * x.1 p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b 2
          _ = _ := by ring
      · simp only [at_p]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have g : Tendsto (fun t : ℝ => 3 * |t| * (f p) ^ 2 * ‖x.1 p‖) (𝓝 0) (𝓝 0) := by
          have : Continuous fun t : ℝ => 3 * |t| * (f p) ^ 2 * ‖x.1 p‖ := by fun_prop
          simpa using this.tendsto 0
        refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) g
        by_cases t0 : t = 0
        · rw [t0]; simp
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr t0)]
        have a := phase_two (t * f p)
        calc _ ≤ 3 * (t * f p) ^ 2 * ‖x.1 p‖ := mul_le_mul_of_nonneg_right a (norm_nonneg _)
          _ = _ := by rw [mul_pow, ← sq_abs t]; ring
    rw [hasDerivAt_iff_tendsto]
    refine (tendsto_zero_iff_norm_tendsto_zero.mp key).congr fun t => ?_
    rw [norm_smul, norm_inv, Complex.norm_real, sub_zero]
  stays t x := rfl
  still t x := by
    rw [← sub_eq_zero, ← map_sub]
    exact on _ fun p hp => by
      show phase (t * f p) * x.1 p - x.1 p = 0
      rw [hp, mul_zero, phase_zero, one_mul, sub_self]

include c in
theorem long {ψ : Dom μ f →ₗ[ℂ] ℂ} (on : ∀ x : Dom μ f, (∀ p, f p = 0 → x.1 p = 0) → ψ x = 0) (thin : μ {p | f p = 0} = 0) (ne : ψ ≠ 0) : ¬Continuous ψ := by
  intro cψ
  refine ne (LinearMap.ext fun x => ?_)
  let g : ℕ → X → ℂ := fun n p => ((max 0 (1 - n * |f p|) : ℝ) : ℂ)
  have cg : ∀ n, Continuous (g n) := fun n => Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub (continuous_const.mul c.abs)))
  have g1 : ∀ n p, ‖g n p‖ ≤ 1 := fun n p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by have : 0 ≤ (n : ℝ) * |f p| := by positivity
                                 linarith)
  have same : ∀ n, ψ (keep c (cg n) (g1 n) x) = ψ x := fun n => by
    rw [← sub_eq_zero, ← map_sub]
    exact on _ fun p hp => by show g n p * x.1 p - x.1 p = 0; simp [g, hp]
  have small : Tendsto (fun n => keep c (cg n) (g1 n) x) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    refine lim (whole_sq x.1) (fun n p => ?_) ?_
    · show ‖g n p * x.1 p‖ ^ 2 ≤ _
      rw [norm_mul]; exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (g1 n p)) 2
    · have ae : ∀ᵐ p ∂μ, f p ≠ 0 := by rw [ae_iff]; simpa using thin
      filter_upwards [ae] with p hp
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |f p|)
      rw [div_lt_iff₀ (abs_pos.mpr hp)] at hN
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (N : ℝ) * |f p| ≤ n * |f p| := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg _)
      show 0 = g n p * x.1 p
      have : g n p = 0 := by simp only [g]; rw [max_eq_left (by linarith)]; simp
      rw [this, zero_mul]
  have := (cψ.tendsto 0).comp small
  rw [map_zero] at this
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (same n).symm) this

include c in
/-- Every state is a limit of states in the domain. -/
theorem dense : DenseRange (inc μ f) := fun x => by
  let g : ℕ → X → ℂ := fun n p => ((max 0 (1 - |f p| / (n + 1)) : ℝ) : ℂ)
  have cg : ∀ n, Continuous (g n) := fun n => Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub (c.abs.div_const _)))
  have g1 : ∀ n p, ‖g n p‖ ≤ 1 := fun n p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by have : 0 ≤ |f p| / ((n : ℝ) + 1) := by positivity
                                 linarith)
  have fg : ∀ n p, ‖(f p : ℂ) * g n p‖ ≤ n + 1 := fun n p => by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := max 0 _) (le_max_left _ _)]
    rcases le_total (1 - |f p| / ((n : ℝ) + 1)) 0 with h | h
    · rw [max_eq_left h, mul_zero]; positivity
    · rw [max_eq_right h]
      have a : |f p| ≤ n + 1 := by rw [sub_nonneg, div_le_one (by positivity)] at h; exact h
      have b : 1 - |f p| / ((n : ℝ) + 1) ≤ 1 := by
        have : 0 ≤ |f p| / ((n : ℝ) + 1) := by positivity
        linarith
      calc _ ≤ (n + 1 : ℝ) * 1 := mul_le_mul a b h (by positivity)
        _ = _ := mul_one _
  let y : ℕ → Dom μ f := fun n => ⟨mul (cg n) (g1 n) x, by
    have : (fun p => (f p : ℂ) * mul (cg n) (g1 n) x p) = fun p => ((f p : ℂ) * g n p) * x p := funext fun p => (mul_assoc _ _ _).symm
    show MemLp _ 2 μ
    rw [this]
    exact (mul ((Complex.continuous_ofReal.comp c).mul (cg n)) (fg n) x).2.2⟩
  refine mem_closure_of_tendsto (f := fun n => (y n : All μ)) (b := atTop) ?_ (Eventually.of_forall fun n => ⟨y n, rfl⟩)
  refine tendsto_sub_nhds_zero_iff.mp (lim (y := fun n => (y n : All μ) - x) (whole_sq x) (fun n p => ?_) (Eventually.of_forall fun p => ?_))
  · show ‖g n p * x p - x p‖ ^ 2 ≤ _
    rw [← sub_one_mul, norm_mul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ?_) 2
    have : g n p - 1 = ((max 0 (1 - |f p| / (n + 1)) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have a := le_max_left 0 (1 - |f p| / ((n : ℝ) + 1))
    have b : max 0 (1 - |f p| / ((n : ℝ) + 1)) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ |f p| / ((n : ℝ) + 1) := by positivity
      linarith)
    constructor <;> linarith
  · show Tendsto (fun n : ℕ => g n p * x p - x p) atTop (𝓝 0)
    have a : Tendsto (fun n : ℕ => |f p| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_mul |f p|
      simpa [mul_one_div] using this
    have b : Tendsto (fun n : ℕ => max 0 (1 - |f p| / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (1 : ℝ))).sub a)
    have := ((Complex.continuous_ofReal.tendsto 1).comp b).mul_const (x p) |>.sub_const (x p)
    simpa using this
end space

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant] [μ.IsOpenPosMeasure] {f v : X → ℝ} {d : X}

/-- This universe does not come back either. -/
theorem leaves (cf : Continuous f) (cv : Continuous v) (null : ∀ p (a : ℝ), f (p + a • d) = f p + a * v p) (thin : μ {p | phase (v p) = 1} = 0) : Leaves (flow (μ := μ) cf) (inc μ f) := fun x y => by
  let w : X → ℂ := fun p => conj (x.1 p) * y.1 p
  have cw : Continuous w := (Complex.continuous_conj.comp x.1.2.1).mul y.1.2.1
  have iw : Integrable w μ := whole x.1 y.1
  let g : ℕ → X → ℂ := fun n p => ((max 0 (min 1 (n + 1 - ‖p‖)) : ℝ) : ℂ)
  have cg : ∀ n, Continuous (g n) := fun n => Complex.continuous_ofReal.comp (by fun_prop)
  have cc : ∀ n, HasCompactSupport (fun p => g n p * w p) := fun n => HasCompactSupport.intro (isCompact_closedBall 0 ((n : ℝ) + 1)) fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hp
    have : g n p = 0 := by simp only [g]; rw [max_eq_left ((min_le_right _ _).trans (by linarith))]; simp
    show g n p * w p = 0
    rw [this, zero_mul]
  have g1 : ∀ n p, ‖g n p - 1‖ ≤ 1 := fun n p => by
    have : g n p - 1 = ((max 0 (min 1 ((n : ℝ) + 1 - ‖p‖)) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have a := le_max_left 0 (min 1 ((n : ℝ) + 1 - ‖p‖))
    have b : max 0 (min 1 ((n : ℝ) + 1 - ‖p‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    constructor <;> linarith
  have small : Tendsto (fun n => ∫ p, ‖g n p * w p - w p‖ ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∫ p, ‖g n p * w p - w p‖ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun p => ‖w p‖) (fun n => (((cg n).mul cw).sub cw).norm.aestronglyMeasurable) iw.norm (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
      · rw [norm_norm, ← sub_one_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (g1 n p)
      · obtain ⟨N, hN⟩ := exists_nat_gt ‖p‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        have : g n p = 1 := by simp only [g]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]; simp
        rw [this, one_mul, sub_self, norm_zero]
    simpa using this
  have cph : ∀ t : ℝ, Continuous fun p => phase (t * f p) := fun t => phase_cont.comp (continuous_const.mul cf)
  have e : ∀ t, ⟪inc μ f x, flow cf t (inc μ f y)⟫_ℂ = ∫ p, phase (t * f p) * w p ∂μ := fun t => by
    show ∫ p, conj (x.1 p) * (phase (t * f p) * y.1 p) ∂μ = _
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
  simp only [e]
  rw [Metric.tendsto_nhds]
  intro ε ε0
  obtain ⟨n, hn⟩ := (small.eventually_lt_const (half_pos ε0)).exists
  have a := (Metric.tendsto_nhds.mp (fades (μ := μ) cf cv null thin ((cg n).mul cw) (cc n))) (ε / 2) (half_pos ε0)
  filter_upwards [a] with t ht
  rw [dist_zero_right] at ht ⊢
  have i₁ : Integrable (fun p => phase (t * f p) * (g n p * w p)) μ := ok ((cg n).mul cw) (cc n) (cph t)
  have i₂ : Integrable (fun p => phase (t * f p) * w p) μ := iw.bdd_mul (cph t).aestronglyMeasurable ⟨1, fun p => (phase_norm _).le⟩
  have b : ‖(∫ p, phase (t * f p) * (g n p * w p) ∂μ) - ∫ p, phase (t * f p) * w p ∂μ‖ < ε / 2 := by
    rw [← integral_sub i₁ i₂]
    refine ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)).trans_lt hn
    exact integral_congr_ae (Eventually.of_forall fun p => by
      show ‖_ * _ - _ * _‖ = _
      rw [← mul_sub, norm_mul, phase_norm, one_mul])
  have := norm_sub_le (∫ p, phase (t * f p) * (g n p * w p) ∂μ) ((∫ p, phase (t * f p) * (g n p * w p) ∂μ) - ∫ p, phase (t * f p) * w p ∂μ)
  rw [sub_sub_cancel] at this
  linarith

theorem cone_leaves (n : ℕ) : Leaves (flow (μ := vol n) (cone_cont n)) (inc (vol n) (cone n)) := by
  obtain ⟨a, b⟩ := direction n
  exact leaves (v := fun p : Momenta n => 2 * (p.1 0 - p.2)) (d := ((Pi.single 0 1, 1) : Momenta n)) (cone_cont n) (by fun_prop) a b

/-- **Time in the expanding universe of Kasner, with a rest of any size.** Take any state that obeys the equation of relativity `∑ y i ^ 2 = p ^ 2`, and any question with two "yes" states or more that finds a state `φ` of the rest. There
    may be infinitely many "yes" states. As near to it as one likes there is a question that sees time: a rule that says what is the same state of the rest at different readings, an energy of the rest, and a history of the rest that obeys
    Schrödinger's equation and in which the rest does change. -/
theorem kasner (n : ℕ) {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] (two : ∀ u : S, ∃ v : S, v ≠ 0 ∧ ⟪u, v⟫_ℂ = 0) {ψ : Dom (vol n) (cone n) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0)
    (on : ∀ x : Dom (vol n) (cone n), (∀ p, cone n p = 0 → x.1 p = 0) → ψ x = 0) (e : S →ₗᵢ[ℂ] Dom (vol n) (cone n)) {φ : S} (rep : ∀ v, ⟪φ, v⟫_ℂ = ψ (e v)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ e' : S →ₗᵢ[ℂ] Dom (vol n) (cone n), (∀ u, ‖e' u - e u‖ ≤ ε * ‖u‖) ∧ ∃ (P : ℝ → S →ₗᵢ[ℂ] All (vol n)) (h : S →L[ℂ] S) (φ' : ℝ → S) (p : ℝ → S → Dom (vol n) (cone n)),
      Rule (Vast.ask (flow (cone_cont n)) (inc (vol n) (cone n)) e') Set.univ P ∧ (∀ u, P 0 u = (e' u).1) ∧ (∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) ∧ (∀ t v, (p t v).1 = P t v ∧ ⟪φ' t, v⟫_ℂ = ψ (p t v)) ∧
        (∀ t, HasDerivAt φ' (h (φ' t)) t) ∧ ¬∃ z : ℝ → ℂ, ∀ t, φ' t = z t • φ' 0 :=
  Vast.vast (world (cone_cont n) on) (dense (cone_cont n)) (long (cone_cont n) on (thin (g := fun y : Fin (n + 1) → ℝ => ∑ i, y i ^ 2) (by fun_prop)) ne) (cone_leaves n) two e rep ε0

#print axioms lim
#print axioms world
#print axioms long
#print axioms dense
#print axioms leaves
#print axioms kasner
end Wide
