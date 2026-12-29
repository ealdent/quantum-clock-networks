import Typical
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- The theorem `typical` for the equation of relativity. In general relativity a flat universe that expands at different rates in different directions (Kasner), with fields without mass, obeys one equation: a sum of
   squares of momenta, one of them with a minus sign, is zero. Here the energy operator multiplies a function of the momenta by any continuous real function `f`, and a state that never changes lives where `f` is zero. -/
namespace Kasner
open MeasureTheory Filter Typical
open scoped InnerProductSpace Topology ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- The states in the domain: continuous functions of the momenta that vanish outside a compact set. -/
def waves (X : Type*) [TopologicalSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {x | Continuous x ∧ HasCompactSupport x}
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' z _ h := ⟨h.1.const_smul z, h.2.comp_left (g := fun y => z • y) (smul_zero z)⟩

def State (_ : Measure X) : Type _ := waves X
instance : AddCommGroup (State μ) := inferInstanceAs (AddCommGroup (waves X))
instance : Module ℂ (State μ) := inferInstanceAs (Module ℂ (waves X))
instance : CoeFun (State μ) fun _ => X → ℂ := ⟨fun x => x.1⟩

theorem ext {x y : State μ} (h : ∀ p, x p = y p) : x = y := Subtype.ext (funext h)
theorem add_at (x y : State μ) (p : X) : (x + y) p = x p + y p := rfl
theorem sub_at (x y : State μ) (p : X) : (x - y) p = x p - y p := rfl
theorem smul_at (z : ℂ) (x : State μ) (p : X) : (z • x) p = z * x p := rfl

variable [BorelSpace X]

theorem whole [IsFiniteMeasureOnCompacts μ] (x y : State μ) : Integrable (fun p => conj (x p) * y p) μ :=
  ((Complex.continuous_conj.comp x.2.1).mul y.2.1).integrable_of_hasCompactSupport y.2.2.mul_left

/-- The product of two states. -/
noncomputable instance core [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] : InnerProductSpace.Core ℂ (State μ) where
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
    have c : Continuous fun p => ‖x p‖ ^ 2 := x.2.1.norm.pow 2
    have i : Integrable (fun p => ‖x p‖ ^ 2) μ := c.integrable_of_hasCompactSupport (x.2.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
    have z := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) i).mp h
    have z' := (c.ae_eq_iff_eq μ continuous_const).mp z
    exact ext fun p => norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp (congrFun z' p))

variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

noncomputable instance : NormedAddCommGroup (State μ) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
noncomputable instance : InnerProductSpace ℂ (State μ) := InnerProductSpace.ofCore core

theorem inner_eq (x y : State μ) : ⟪x, y⟫_ℂ = ∫ p, conj (x p) * y p ∂μ := rfl

theorem sq (x : State μ) : ‖x‖ ^ 2 = ∫ p, ‖x p‖ ^ 2 ∂μ := by
  have : ((‖x‖ ^ 2 : ℝ) : ℂ) = ((∫ p, ‖x p‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have a : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← a, inner_eq, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp [Complex.conj_mul'])
  exact_mod_cast this

omit [μ.IsOpenPosMeasure] in
theorem whole_sq (x : State μ) : Integrable (fun p => ‖x p‖ ^ 2) μ :=
  (x.2.1.norm.pow 2).integrable_of_hasCompactSupport (x.2.2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))

theorem bound {x y : State μ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ p, ‖x p‖ ≤ c * ‖y p‖) : ‖x‖ ≤ c * ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, sq, sq, ← integral_const_mul]
  refine integral_mono (whole_sq x) ((whole_sq y).const_mul _) fun p => ?_
  show ‖x p‖ ^ 2 ≤ c ^ 2 * ‖y p‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h p) 2

/-- A function of the momenta as an operator. -/
def mul {g : X → ℂ} (c : Continuous g) : State μ →ₗ[ℂ] State μ where
  toFun x := ⟨fun p => g p * x p, c.mul x.2.1, x.2.2.mul_left⟩
  map_add' _ _ := ext fun _ => mul_add _ _ _
  map_smul' _ _ := ext fun _ => mul_left_comm _ _ _

theorem mul_at {g : X → ℂ} (c : Continuous g) (x : State μ) (p : X) : mul c x p = g p * x p := rfl

noncomputable def phase (a : ℝ) : ℂ := Complex.exp (-Complex.I * a)

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem phase_conj (a : ℝ) : conj (phase a) * phase a = 1 := by
  unfold phase; rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, show -(-Complex.I) * (a : ℂ) + -Complex.I * a = 0 by ring, Complex.exp_zero]
theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by
  unfold phase; rw [Complex.norm_exp]; simp
theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_two (a : ℝ) : ‖phase a - 1 - -Complex.I * a‖ ≤ 3 * a ^ 2 := by
  have n : ‖-Complex.I * (a : ℂ)‖ = |a| := by simp
  by_cases h : |a| ≤ 1
  · have := Complex.norm_exp_sub_one_sub_id_le (x := -Complex.I * a) (by rwa [n])
    rw [n, sq_abs] at this
    unfold phase; nlinarith [sq_nonneg a]
  · push_neg at h
    have i : ‖phase a - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [phase_norm, norm_one]; norm_num)
    have j := norm_sub_le (phase a - 1) (-Complex.I * a)
    rw [n] at j
    have : |a| ^ 2 = a ^ 2 := sq_abs a
    have : |a| ≤ |a| ^ 2 := by nlinarith
    have : (1 : ℝ) ≤ |a| ^ 2 := by nlinarith
    linarith

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem phase_one (a : ℝ) : ‖phase a - 1‖ ≤ 4 * |a| := by
  by_cases h : |a| ≤ 1
  · have j := norm_add_le (phase a - 1 - -Complex.I * a) (-Complex.I * a)
    rw [sub_add_cancel, show ‖-Complex.I * (a : ℂ)‖ = |a| by simp] at j
    have := phase_two a
    have e : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [abs_nonneg a]
  · push_neg at h
    have i : ‖phase a - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [phase_norm, norm_one]; norm_num)
    linarith

variable {f : X → ℝ} (c : Continuous f)

/-- The symmetry made by the energy operator `f`. -/
noncomputable def flow (t : ℝ) : State μ →ₗᵢ[ℂ] State μ :=
  LinearMap.isometryOfInner (mul (g := fun p => phase (t * f p)) (phase_cont.comp (continuous_const.mul c))) fun x y => by
    rw [inner_eq, inner_eq]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show conj (phase (t * f p) * x p) * (phase (t * f p) * y p) = conj (x p) * y p
    rw [map_mul]
    linear_combination (conj (x p) * y p) * phase_conj (t * f p)

theorem flow_at (t : ℝ) (x : State μ) (p : X) : flow c t x p = phase (t * f p) * x p := rfl

/-- The energy operator itself. -/
def energy : State μ →ₗ[ℂ] State μ := mul (g := fun p => (f p : ℂ)) (Complex.continuous_ofReal.comp c)

theorem energy_at (x : State μ) (p : X) : energy c x p = f p * x p := rfl

/-- **This is a universe** in the sense of `typical`, in each state `ψ` that only depends on the values where `f` is zero. -/
theorem world {ψ : State μ →ₗ[ℂ] ℂ} (on : ∀ x : State μ, (∀ p, f p = 0 → x p = 0) → ψ x = 0) : World (flow c) LinearIsometry.id (fun t => flow c t) (energy c) ψ where
  none x := ext fun p => by rw [flow_at, zero_mul, phase_zero, one_mul]
  add s t x := ext fun p => by rw [flow_at, flow_at, flow_at, add_mul, phase_add, mul_assoc]
  cont x := by
    have l : ∀ s t, ‖flow c s x - flow c t x‖ ≤ 4 * |s - t| * ‖energy c x‖ := fun s t => bound (by positivity) fun p => by
      rw [sub_at, flow_at, flow_at, energy_at, ← sub_mul, show s * f p = (s - t) * f p + t * f p by ring, phase_add, ← sub_one_mul, norm_mul, norm_mul, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := phase_one ((s - t) * f p)
      rw [abs_mul] at this
      calc _ ≤ 4 * (|s - t| * |f p|) * ‖x p‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := by ring
    refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => l s t) ?_
    have : Continuous fun s : ℝ => 4 * |s - t| * ‖energy c x‖ := by fun_prop
    simpa using this.tendsto t
  energy x := by
    show HasDerivAt (fun t => flow c t x) (-Complex.I • energy c x) 0
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε e
    have l : ∀ t : ℝ, ‖flow c t x - flow c 0 x - (t - 0) • (-Complex.I • energy c x)‖ ≤ 3 * t ^ 2 * ‖energy c (energy c x)‖ := fun t => bound (by positivity) fun p => by
      have : (flow c t x - flow c 0 x - (t - 0) • (-Complex.I • energy c x)) p = (phase (t * f p) - 1 - -Complex.I * ((t * f p : ℝ) : ℂ)) * x p := by
        rw [sub_at, sub_at, flow_at, flow_at, zero_mul, phase_zero, sub_zero]
        show _ - _ - ((t : ℂ)) * (-Complex.I * (f p * x p)) = _
        push_cast; ring
      rw [this, energy_at, energy_at, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have a := phase_two (t * f p)
      have b : |f p| * |f p| = f p ^ 2 := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
      calc _ ≤ 3 * (t * f p) ^ 2 * ‖x p‖ := mul_le_mul_of_nonneg_right a (norm_nonneg _)
        _ = 3 * t ^ 2 * (|f p| * |f p| * ‖x p‖) := by rw [b]; ring
        _ = _ := by ring
    set N := ‖energy c (energy c x)‖
    have N0 : 0 ≤ N := norm_nonneg _
    have d : 0 < ε / (3 * N + 1) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) d] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at ht
    refine (l t).trans ?_
    rw [sub_zero, Real.norm_eq_abs, ← sq_abs t]
    nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) N0]
  stays t x := rfl
  still t x := by
    rw [← sub_eq_zero, ← map_sub]
    exact on _ fun p hp => by rw [sub_at, flow_at, hp, mul_zero, phase_zero, one_mul, sub_self]

include c in
/-- A state that lives where `f` is zero has no finite length, if this place has no volume. Near this place every state can be cut off without changing what `ψ` says about it. -/
theorem long {ψ : State μ →ₗ[ℂ] ℂ} (on : ∀ x : State μ, (∀ p, f p = 0 → x p = 0) → ψ x = 0) (thin : μ {p | f p = 0} = 0) (ne : ψ ≠ 0) : ¬Continuous ψ := by
  intro cψ
  refine ne (LinearMap.ext fun x => ?_)
  let g : ℕ → X → ℂ := fun n p => ((max 0 (1 - n * |f p|) : ℝ) : ℂ)
  have cg : ∀ n, Continuous (g n) := fun n => Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub (continuous_const.mul c.abs)))
  have g1 : ∀ n p, ‖g n p‖ ≤ 1 := fun n p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by have : 0 ≤ (n : ℝ) * |f p| := by positivity
                                 linarith)
  have same : ∀ n, ψ (mul (cg n) x) = ψ x := fun n => by
    rw [← sub_eq_zero, ← map_sub]
    exact on _ fun p hp => by rw [sub_at, mul_at]; simp [g, hp]
  have small : Tendsto (fun n => ‖mul (cg n) x‖ ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∫ p, ‖mul (cg n) x p‖ ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun p => ‖x p‖ ^ 2) (fun n => (whole_sq _).aestronglyMeasurable) (whole_sq x) (fun n => Eventually.of_forall fun p => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_at, norm_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (g1 n p)) 2
      · have ae : ∀ᵐ p ∂μ, f p ≠ 0 := by rw [ae_iff]; simpa using thin
        filter_upwards [ae] with p hp
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / |f p|)
        rw [div_lt_iff₀ (abs_pos.mpr hp)] at hN
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have : (N : ℝ) * |f p| ≤ n * |f p| := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg _)
        have : g n p = 0 := by simp only [g]; rw [max_eq_left (by linarith)]; simp
        rw [mul_at, this]; simp
    simpa only [sq, integral_zero] using this
  have small' : Tendsto (fun n => mul (cg n) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using small.sqrt
  have := (cψ.tendsto 0).comp small'
  rw [map_zero] at this
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (same n).symm) this

/-- If a state says anything, the energy is not a number. -/
theorem varied {ψ : State μ →ₗ[ℂ] ℂ} (on : ∀ x : State μ, (∀ p, f p = 0 → x p = 0) → ψ x = 0) (thin : μ {p | f p = 0} = 0) (ne : ψ ≠ 0) (z : ℂ) : ∃ x : State μ, energy c x ≠ z • x := by
  -- A state that `ψ` says something about is not zero at some place where `f` is zero, and it does not vanish at all places where `f` is not zero.
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push_neg at h; exact ne (LinearMap.ext h)
  refine ⟨x, fun h => ?_⟩
  have at_p : ∀ p, f p * x p = z * x p := fun p => congrArg (fun y : State μ => y p) h
  by_cases z0 : z = 0
  · have : x = 0 := ext fun p => by
      have ae : (fun p => x p) =ᵐ[μ] fun _ => (0 : ℂ) := by
        have : ∀ᵐ p ∂μ, f p ≠ 0 := by rw [ae_iff]; simpa using thin
        filter_upwards [this] with p hp
        have := at_p p
        rw [z0, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr hp)
      exact congrFun ((x.2.1.ae_eq_iff_eq μ continuous_const).mp ae) p
    exact hx (by rw [this, map_zero])
  · refine hx (on x fun p hp => ?_)
    have := at_p p
    rw [hp, Complex.ofReal_zero, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left z0

/-- **Time for the equation of relativity.** Let the energy operator be any continuous function `f` of the momenta that is zero on a set without volume. In every state that obeys the equation "`f` is zero", almost every question
    sees time. -/
theorem constraint {ψ : State μ →ₗ[ℂ] ℂ} (on : ∀ x : State μ, (∀ p, f p = 0 → x p = 0) → ψ x = 0) (thin : μ {p | f p = 0} = 0) (ne : ψ ≠ 0) (k : ℕ) :
    Dense {q : Fin (k + 2) → State μ | Time (flow c) LinearIsometry.id ψ q} ∧
      ∀ q₀ : Fin (k + 2) → State μ, ∃ q₁ : Fin (k + 2) → State μ, {s : ℝ | ¬Time (flow c) LinearIsometry.id ψ fun i => q₀ i + (s : ℂ) • (q₁ i - q₀ i)}.Finite :=
  typical (world c on) (fun x => subset_closure ⟨x, rfl⟩) (long c on thin ne) (varied c on thin ne) k

/-- The squares: `f (y, p) = g y - p ^ 2` is zero on a set without volume, for each continuous function `g` of the other momenta. -/
theorem thin {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {ν : Measure Y} [SFinite ν] {g : Y → ℝ} (cg : Continuous g) :
    (ν.prod (volume : Measure ℝ)) {p : Y × ℝ | g p.1 - p.2 ^ 2 = 0} = 0 := by
  have cl : IsClosed {p : Y × ℝ | g p.1 - p.2 ^ 2 = 0} := isClosed_eq (by fun_prop) continuous_const
  rw [Measure.measure_prod_null cl.measurableSet]
  refine Eventually.of_forall fun y => ?_
  refine Set.Finite.measure_zero (Set.Finite.subset (Set.toFinite {√(g y), -√(g y)}) fun p hp => ?_) _
  have h : g y - p ^ 2 = 0 := hp
  have : √(g y) = |p| := by rw [show g y = p ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, this]
  rcases abs_choice p with e | e <;> rw [e] <;> simp

/-- A solution: any superposition, with the amplitude `a`, of the places where `f` is zero. -/
noncomputable def solution (σ : Measure X) [IsFiniteMeasureOnCompacts σ] {a : X → ℂ} (ca : Continuous a) : State μ →ₗ[ℂ] ℂ where
  toFun x := ∫ p, a p * x p ∂σ
  map_add' x y := by
    have i : ∀ x : State μ, Integrable (fun p => a p * x p) σ := fun x => (ca.mul x.2.1).integrable_of_hasCompactSupport x.2.2.mul_left
    rw [← integral_add (i x) (i y)]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_add _ _ _)
  map_smul' z x := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)

theorem solution_on {σ : Measure X} [IsFiniteMeasureOnCompacts σ] {a : X → ℂ} (ca : Continuous a) (out : σ {p | f p ≠ 0} = 0) (x : State μ) (h : ∀ p, f p = 0 → x p = 0) : solution (μ := μ) σ ca x = 0 := by
  show ∫ p, a p * x p ∂σ = 0
  refine integral_eq_zero_of_ae ?_
  have : ∀ᵐ p ∂σ, f p = 0 := by rw [ae_iff]; exact out
  filter_upwards [this] with p hp
  rw [h p hp, mul_zero]; rfl

/-- **The expanding universe of Kasner.** There are `n` momenta `y i` with positive squares, for the two differences between the rates of expansion and for the fields without mass, and one momentum `p` with a negative square, for the
    volume. In every state that obeys the equation `∑ y i ^ 2 = p ^ 2`, almost every question sees time. -/
theorem kasner (n : ℕ) {ψ : State ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0)
    (on : ∀ x : State ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)), (∀ p, (∑ i, p.1 i ^ 2) - p.2 ^ 2 = 0 → x p = 0) → ψ x = 0) (k : ℕ) :
    Dense {q : Fin (k + 2) → State ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) |
      Time (flow (f := fun p : (Fin n → ℝ) × ℝ => (∑ i, p.1 i ^ 2) - p.2 ^ 2) (by fun_prop)) LinearIsometry.id ψ q} :=
  (constraint (by fun_prop) on (thin (g := fun y : Fin n → ℝ => ∑ i, y i ^ 2) (by fun_prop)) ne k).1

/-- There are such states. The simplest says of each `x` its value at one place `p₀` where `f` is zero: a universe with sharp momenta. -/
theorem sharp {Z : Type*} [PseudoMetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {f : Z → ℝ} {p₀ : Z} (h : f p₀ = 0) :
    ∃ ψ : State μ →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ (∀ x, ψ x = x p₀) ∧ ∀ x : State μ, (∀ p, f p = 0 → x p = 0) → ψ x = 0 := by
  let ψ : State μ →ₗ[ℂ] ℂ := { toFun := fun x => x p₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨ψ, fun z => ?_, fun _ => rfl, fun x o => o p₀ h⟩
  let x : State μ := ⟨fun p => ((max 0 (1 - dist p p₀) : ℝ) : ℂ), Complex.continuous_ofReal.comp (by fun_prop), HasCompactSupport.intro (isCompact_closedBall p₀ 1) fun p hp => by
    rw [Metric.mem_closedBall, not_le] at hp
    rw [max_eq_left (by linarith), Complex.ofReal_zero]⟩
  have : ψ x = 0 := by rw [z]; rfl
  have e : ψ x = ((max 0 (1 - dist p₀ p₀) : ℝ) : ℂ) := rfl
  rw [e, dist_self] at this
  norm_num at this

#print axioms world
#print axioms long
#print axioms varied
#print axioms constraint
#print axioms thin
#print axioms solution_on
#print axioms kasner
#print axioms sharp
end Kasner
