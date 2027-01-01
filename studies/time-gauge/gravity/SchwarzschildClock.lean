import SchwarzschildStates
import Kasner
import Stretched
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Two parametrization clocks in vacuum Schwarzschild gravity

Take the two end clocks and their constraint equations as inputs, in
units G = c = ℏ = 1 with the mass reference unit one. The positive-mass
coordinate x is log m. The physical inner product uses dx. First solve
the bulk and both boundary equations pointwise. Only then identify
solutions equal almost everywhere on an initial slice.
-/

noncomputable section
namespace Schwarzschild.Clock
open MeasureTheory Filter Stretched
open Kasner (phase phase_norm phase_zero phase_add phase_cont)
open scoped InnerProductSpace Topology ComplexConjugate

abbrev History := ℝ → ℝ → Quantum.State

/-- The two equations are (+π₊ + m)Ψ = 0 and (−π₋ + m)Ψ = 0,
    with π = −i∂. The bulk momentum equations hold at every pair of readings. -/
def Solution (Ψ : History) : Prop :=
  (∀ u v, Quantum.Dirac (Ψ u v)) ∧
  ∀ (m : ℝ), 0 < m → ∀ X, Embedding.Allowed X → ∀ u v,
    HasDerivAt (fun t => Ψ t v m X) (-Complex.I * m * Ψ u v m X) u ∧
    HasDerivAt (fun t => Ψ u t m X) (Complex.I * m * Ψ u v m X) v

def initial (Ψ : History) (x : ℝ) := Ψ 0 0 (Real.exp x) Embedding.base
def evolve (f : ℝ → ℂ) (u v m : ℝ) := phase ((u - v) * m) * f (Real.log m)

theorem plus (f : ℝ → ℂ) (u v m : ℝ) :
    HasDerivAt (fun t => evolve f t v m) (-Complex.I * m * evolve f u v m) u := by
  have h := (((((hasDerivAt_id' u).sub_const v).mul_const m).ofReal_comp.const_mul
    (-Complex.I)).cexp).mul_const (f (Real.log m))
  exact h.congr_deriv (by unfold evolve Kasner.phase; push_cast; ring)

theorem minus (f : ℝ → ℂ) (u v m : ℝ) :
    HasDerivAt (fun t => evolve f u t m) (Complex.I * m * evolve f u v m) v := by
  have h := (((((hasDerivAt_id' v).const_sub u).mul_const m).ofReal_comp.const_mul
    (-Complex.I)).cexp).mul_const (f (Real.log m))
  exact h.congr_deriv (by unfold evolve Kasner.phase; push_cast; ring)

private theorem constant (F : ℝ → ℂ) (der : ∀ t, HasDerivAt F 0 t) (s : ℝ) : F s = F 0 :=
  is_const_of_deriv_eq_zero (fun t => (der t).differentiableAt) (fun t => (der t).deriv) s 0

/-- No dependence on the bulk embedding or the sum of the end-clock
    readings remains. The relative sign follows from the two constraints. -/
theorem solve {Ψ : History} (h : Solution Ψ) (u v m : ℝ) (hm : 0 < m)
    (X : Embedding) (hx : Embedding.Allowed X) :
    Ψ u v m X = evolve (initial Ψ) u v m := by
  let F := fun s t => evolve (fun _ => 1) t s m * Ψ s t m X
  have d := h.2 m hm X hx
  have a : F u v = F 0 v := by
    refine constant (fun t => F t v) (fun t => ?_) u
    exact ((minus (fun _ => 1) v t m).mul (d t v).1).congr_deriv (by ring)
  have b : F 0 v = F 0 0 := by
    refine constant (fun t => F 0 t) (fun t => ?_) v
    exact ((plus (fun _ => 1) t 0 m).mul (d 0 t).2).congr_deriv (by ring)
  obtain ⟨f, e⟩ := (Quantum.dirac_iff_mass _).mp (h.1 0 0)
  have z : F 0 0 = initial Ψ (Real.log m) := by
    simp only [F, evolve, initial, Real.exp_log hm, sub_self, zero_mul, phase_zero, one_mul,
      e m hm X hx, e m hm _ Embedding.base_allowed]
  rw [evolve, ← z, ← b, ← a]
  simp only [F, evolve, mul_one, ← mul_assoc, ← phase_add,
    show (u - v) * m + (v - u) * m = 0 by ring, phase_zero, one_mul]

theorem solution_iff (Ψ : History) :
    Solution Ψ ↔ ∃ f : ℝ → ℂ, ∀ u v m, 0 < m → ∀ X, Embedding.Allowed X →
      Ψ u v m X = evolve f u v m := by
  constructor
  · exact fun h => ⟨initial Ψ, solve h⟩
  rintro ⟨f, e⟩
  refine ⟨fun u v => (Quantum.dirac_iff_mass _).mpr ⟨evolve f u v, e u v⟩, fun m hm X hx u v => ?_⟩
  simp only [fun s t => e s t m hm X hx]
  exact ⟨plus _ _ _ _, minus _ _ _ _⟩

abbrev dx := (volume : Measure ℝ)
abbrev H := Lp ℂ 2 dx

def amplitude (s : ℝ) (x : ℝ) := phase (s * Real.exp x)

theorem factor_norm (s x : ℝ) : ‖amplitude s x‖ = 1 := phase_norm _
theorem factor_cont (s : ℝ) : Continuous (amplitude s) :=
  phase_cont.comp (continuous_const.mul Real.continuous_exp)

theorem mass_mem (s : ℝ) (y : H) : MemLp (fun x => amplitude s x * y x) 2 dx :=
  (Lp.memLp y).congr_norm ((factor_cont s).aestronglyMeasurable.mul (Lp.aestronglyMeasurable y))
    (Eventually.of_forall fun x => by rw [norm_mul, factor_norm, one_mul])

def applyPhase (s : ℝ) (y : H) : H := (mass_mem s y).toLp _
theorem apply_ae (s : ℝ) (y : H) :
    ⇑(applyPhase s y) =ᵐ[dx] fun x => amplitude s x * y x := (mass_mem s y).coeFn_toLp

/-- Positive mass generates a unitary group on all of L²(log mass). -/
def W (s : ℝ) : H →ₗᵢ[ℂ] H where
  toFun := applyPhase s
  map_add' f g := by
    apply Lp.ext
    filter_upwards [apply_ae s (f + g), Lp.coeFn_add f g, Lp.coeFn_add (applyPhase s f) (applyPhase s g),
      apply_ae s f, apply_ae s g] with x h add out p q
    simp only [h, add, out, p, q, Pi.add_apply, mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [apply_ae s (z • f), Lp.coeFn_smul z f, Lp.coeFn_smul z (applyPhase s f),
      apply_ae s f] with x h sm out p
    simp only [h, sm, out, p, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' y := by
    show ‖applyPhase s y‖ = ‖y‖
    rw [applyPhase, Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Eventually.of_forall fun x => by rw [norm_mul, factor_norm, one_mul]))

theorem W_ae (s : ℝ) (y : H) :
    ⇑(W s y) =ᵐ[dx] fun x => amplitude s x * y x := apply_ae _ _

theorem matrix_element (f g : H) (s : ℝ) :
    ⟪f, W s g⟫_ℂ = ∫ x, amplitude s x * ⟪f x, g x⟫_ℂ ∂dx := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [W_ae s g] with x h
  rw [h, RCLike.inner_apply, RCLike.inner_apply, mul_assoc]

theorem weak (f g : H) : Continuous (fun s => ⟪f, W s g⟫_ℂ) := by
  simp only [matrix_element]
  apply continuous_iff_continuousAt.mpr
  intro s
  have i : Integrable (fun x => ⟪f x, g x⟫_ℂ) dx := L2.integrable_inner f g
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖⟪f x, g x⟫_ℂ‖)
    (Eventually.of_forall fun t => (factor_cont t).aestronglyMeasurable.mul i.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) i.norm
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, factor_norm, one_mul]
  · exact ((phase_cont.comp (continuous_id.mul continuous_const)).mul continuous_const).tendsto s

theorem dynamics : Motion W where
  none f := by
    apply Lp.ext
    filter_upwards [W_ae 0 f] with x h
    simp only [h, amplitude, zero_mul, phase_zero, one_mul]
  add s t f := by
    apply Lp.ext
    filter_upwards [W_ae (s + t) f, W_ae s (W t f), W_ae t f] with x h ht hs
    simp only [h, ht, hs, amplitude, add_mul, phase_add, mul_assoc]
  cont f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have e (s : ℝ) : ‖W s f - W t f‖ ^ 2 = 2 * ‖f‖ ^ 2 - 2 * (⟪W t f, W s f⟫_ℂ).re := by
      rw [norm_sub_rev, @norm_sub_sq ℂ, LinearIsometry.norm_map, LinearIsometry.norm_map]
      show ‖f‖ ^ 2 - 2 * (⟪W t f, W s f⟫_ℂ).re + ‖f‖ ^ 2 = _
      ring
    have c : Continuous fun s => ‖W s f - W t f‖ ^ 2 := by
      simp only [e]
      exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (weak _ _)))
    have z : Tendsto (fun s => ‖W s f - W t f‖ ^ 2) (𝓝 t) (𝓝 0) := by simpa using c.tendsto t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using z.sqrt

theorem unitary (s : ℝ) : Function.Bijective (W s) :=
  ⟨(W s).injective, fun y => ⟨W (-s) y, dynamics.back s _⟩⟩

/-- Physical solutions have finite norm in the chosen log-mass measure. -/
def Physical (Ψ : History) := Solution Ψ ∧ MemLp (initial Ψ) 2 dx
def prepared (y : H) : History := fun u v m _ => evolve y u v m

theorem prepared_initial (y : H) : initial (prepared y) = ⇑y := by
  funext x
  simp [initial, prepared, evolve, phase_zero]

theorem realize (y : H) : Physical (prepared y) := by
  refine ⟨(solution_iff _).mpr ⟨y, fun _ _ _ _ _ _ => rfl⟩, ?_⟩
  rw [prepared_initial]
  exact Lp.memLp _

def data {Ψ : History} (h : Physical Ψ) : H := h.2.toLp _

theorem onto (y : H) : data (realize y) = y := by
  refine Lp.ext ((realize y).2.coeFn_toLp.trans ?_)
  rw [prepared_initial]

/-- Equality in the physical space identifies exactly the almost-everywhere
    equal initial profiles. No point evaluation on an L² class is required. -/
theorem same {Ψ Φ : History} (h : Physical Ψ) (k : Physical Φ) :
    data h = data k ↔ initial Ψ =ᵐ[dx] initial Φ := by
  constructor
  · intro e
    exact h.2.coeFn_toLp.symm.trans ((EventuallyEq.of_eq (congrArg
      (fun y : H => (⇑y : ℝ → ℂ)) e)).trans k.2.coeFn_toLp)
  exact fun e => Lp.ext (h.2.coeFn_toLp.trans (e.trans k.2.coeFn_toLp.symm))

/-- At any allowed embedding, evaluation at the two supplied boundary
    readings recovers exactly the evolved physical vector, almost everywhere. -/
theorem conditional {Ψ : History} (h : Physical Ψ) (u v : ℝ) {X : Embedding}
    (hx : Embedding.Allowed X) :
    (fun x => Ψ u v (Real.exp x) X) =ᵐ[dx] ⇑(W (u - v) (data h)) := by
  filter_upwards [W_ae (u - v) (data h), h.2.coeFn_toLp] with x hw he
  rw [solve h.1 _ _ _ (Real.exp_pos _) _ hx, hw, evolve, Real.log_exp, ← he]
  rfl

#print axioms solution_iff
#print axioms dynamics
#print axioms unitary
#print axioms realize
#print axioms onto
#print axioms same
#print axioms conditional
end Schwarzschild.Clock
