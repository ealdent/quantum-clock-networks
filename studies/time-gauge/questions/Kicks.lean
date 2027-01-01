import Upward
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- What a lowest energy says for a quantum field. The questions about a field without forces, such as light, are asked with operators `W h`. Each of them also kicks the field: it adds to it a wave that does not fluctuate. A strong kick gives the state an energy that grows with the square of the strength, and this part is the energy which the added wave has without quantum theory. So if the energy of all states has a lowest value on the way from one occasion to another one, then the energy without quantum theory is not negative, for any wave and at any time on the way. This is how the bare questions tell for a field with light that time goes forward at every place. -/
namespace Kicks
open Filter Topology Complex
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {K : Type*} [AddCommGroup K] [Module ℝ K]

/-- **The questions about a free field.** `h` says over which stretch and with which weight the field is asked for. Two questions in turn are one question, up to a phase, and the phase `σ h k` says how far the two disturb each other. -/
structure Weyl (W : K → J ≃ₗᵢ[ℂ] J) (σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) : Prop where
  add : ∀ h k x, W h (W k x) = exp (I * σ h k) • W (h + k) x
  self : ∀ h, σ h h = 0

variable {W : K → J ≃ₗᵢ[ℂ] J} {σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ}

namespace Weyl
variable (w : Weyl W σ)
include w

theorem anti (h k : K) : σ h k = -σ k h := by
  have := w.self (h + k)
  simp only [map_add, LinearMap.add_apply, w.self] at this
  linarith

theorem zero (x : J) : W 0 x = x := (W 0).injective (by
  have := w.add 0 0 x
  rwa [map_zero, ofReal_zero, mul_zero, exp_zero, one_smul, add_zero] at this)

/-- The same relation, solved for the kick by the sum. -/
theorem sum (h k : K) (x : J) : W (h + k) x = exp (-(I * σ h k)) • W h (W k x) := by
  rw [w.add, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]

theorem swap (h k : K) (x : J) : W h (W k x) = exp (I * (2 * σ h k : ℝ)) • W k (W h x) := by
  rw [w.add, w.add k h, add_comm k h, smul_smul, ← exp_add, w.anti k h]
  congr 2
  push_cast; ring

end Weyl

/-- If the phases `exp (i t f)` go to one for every `t`, then `f` goes to zero. -/
theorem settle {f : ℝ → ℝ} (h : ∀ t : ℝ, Tendsto (fun ε => exp (I * (t * f ε : ℝ))) (𝓝 0) (𝓝 1)) : Tendsto f (𝓝 0) (𝓝 0) := by
  let g : ℝ → ℂ := fun ε => ∫ t in (0 : ℝ)..1, exp (I * (t * f ε : ℝ))
  have lim : Tendsto g (𝓝 0) (𝓝 1) := by
    have : Tendsto g (𝓝 0) (𝓝 (∫ _ in (0 : ℝ)..1, (1 : ℂ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) (Eventually.of_forall fun ε => (by fun_prop : Continuous fun t : ℝ => exp (I * (t * f ε : ℝ))).aestronglyMeasurable) (Eventually.of_forall fun ε => Eventually.of_forall fun t _ => ?_) intervalIntegrable_const (Eventually.of_forall fun t _ => h t)
      rw [mul_comm, norm_exp_ofReal_mul_I]
    rwa [intervalIntegral.integral_const, sub_zero, one_smul] at this
  have eq : ∀ ε, I * f ε * g ε = exp (I * (1 * f ε : ℝ)) - 1 := fun ε => by
    have d : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => exp (I * (t * f ε : ℝ))) (exp (I * (t * f ε : ℝ)) * (I * f ε)) t := fun t _ => by
      have : HasDerivAt (fun t : ℝ => I * ((t * f ε : ℝ) : ℂ)) (I * f ε) t := by
        have := (((hasDerivAt_id t).mul_const (f ε)).ofReal_comp).const_mul I
        simpa using this
      exact this.cexp
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt d ((by fun_prop : Continuous fun t : ℝ => exp (I * (t * f ε : ℝ)) * (I * f ε)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_mul_const, zero_mul, ofReal_zero, mul_zero, exp_zero] at this
    rw [← this, mul_comm]
  have top : Tendsto (fun ε => I * f ε * g ε) (𝓝 0) (𝓝 0) := by
    simp only [eq]
    have := (h 1).sub_const 1
    rwa [sub_self] at this
  have q : Tendsto (fun ε => (I * f ε * g ε) / g ε * -I) (𝓝 0) (𝓝 (0 / 1 * -I)) := (top.div lim one_ne_zero).mul_const _
  rw [zero_div, zero_mul] at q
  have : Tendsto (fun ε => ((f ε : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := q.congr' ((lim.eventually_ne one_ne_zero).mono fun ε hε => by
    show I * f ε * g ε / g ε * -I = f ε
    rw [mul_div_assoc, div_self hε, mul_one, mul_comm I, mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one])
  have := (continuous_re.tendsto _).comp this
  simpa using this

/-- An angle that does not jump changes at a rate if its phase does. -/
theorem angle {f : ℝ → ℝ} {c : ℂ} (h0 : f 0 = 0) (cf : Tendsto f (𝓝 0) (𝓝 0)) (hc : HasDerivAt (fun ε => exp (I * f ε)) c 0) : ∃ d, HasDerivAt f d 0 := by
  have s : HasDerivAt (fun ε => Real.sin (f ε)) c.im 0 := by
    have := (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
    show Real.sin (f ε) = (exp (I * f ε)).im
    rw [mul_comm, exp_ofReal_mul_I_im]
  have a : HasDerivAt Real.arcsin (1 : ℝ)⁻¹ (Real.sin (f 0)) := by
    rw [h0, Real.sin_zero]
    refine HasDerivAt.of_local_left_inverse (f := Real.sin) Real.continuous_arcsin.continuousAt ?_ one_ne_zero ?_
    · simpa only [Real.arcsin_zero, Real.cos_zero] using Real.hasDerivAt_sin (Real.arcsin 0)
    · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with y hy
      exact Real.sin_arcsin hy.1 hy.2
  have := a.comp 0 s
  refine ⟨_, this.congr_of_eventuallyEq ?_⟩
  have pi := Real.pi_pos
  filter_upwards [cf.eventually (Icc_mem_nhds (show -(Real.pi / 2) < 0 by linarith) (show 0 < Real.pi / 2 by linarith))] with ε hε
  exact (Real.arcsin_sin hε.1 hε.2).symm

/-- Motions that do not jump, applied to a state that changes at the rate `b`. -/
theorem carry {U : ℝ → J ≃ₗᵢ[ℂ] J} (cU : ∀ z, Tendsto (fun ε => U ε z) (𝓝 0) (𝓝 (U 0 z))) {x : ℝ → J} {b : J} (hx : HasDerivAt x b 0) : HasDerivAt (fun ε => U ε (x ε - x 0)) (U 0 b) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hx ⊢
  simp only [zero_add] at hx ⊢
  have key : ∀ t : ℝ, t⁻¹ • (U t (x t - x 0) - U 0 (x 0 - x 0)) = U t (t⁻¹ • (x t - x 0)) := fun t => by
    rw [sub_self, map_zero, sub_zero]
    exact ((U t).toLinearEquiv.toLinearMap.map_smul_of_tower t⁻¹ _).symm
  simp only [key]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx ⊢
  have c := tendsto_iff_norm_sub_tendsto_zero.mp ((cU b).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using hx.add c)
  have : U t (t⁻¹ • (x t - x 0)) - U 0 b = U t (t⁻¹ • (x t - x 0) - b) + (U t b - U 0 b) := by rw [map_sub]; abel
  rw [this]
  exact (norm_add_le _ _).trans (by rw [(U t).norm_map])

theorem carry_on {U : ℝ → J ≃ₗᵢ[ℂ] J} (cU : ∀ z, Tendsto (fun ε => U ε z) (𝓝 0) (𝓝 (U 0 z))) {x : ℝ → J} {a b : J} (hx : HasDerivAt x b 0) (h : HasDerivAt (fun ε => U ε (x 0)) a 0) : HasDerivAt (fun ε => U ε (x ε)) (a + U 0 b) 0 :=
  (h.add (carry cU hx)).congr_of_eventuallyEq (Eventually.of_forall fun ε => by
    show U ε (x ε) = U ε (x 0) + U ε (x ε - x 0)
    rw [← map_add, add_sub_cancel])

theorem carry_back {U : ℝ → J ≃ₗᵢ[ℂ] J} (cU : ∀ z, Tendsto (fun ε => U ε z) (𝓝 0) (𝓝 (U 0 z))) {x : ℝ → J} {a b : J} (hx : HasDerivAt x b 0) (h : HasDerivAt (fun ε => U ε (x ε)) a 0) : HasDerivAt (fun ε => U ε (x 0)) (a - U 0 b) 0 :=
  (h.sub (carry cU hx)).congr_of_eventuallyEq (Eventually.of_forall fun ε => by
    show U ε (x 0) = U ε (x ε) - U ε (x ε - x 0)
    rw [← map_sub, sub_sub_cancel])

/-- If the motions change at a rate for the states of a dense set, they do not jump for any state. -/
theorem strong {V : ℝ → J ≃ₗᵢ[ℂ] J} {D : Set J} (de : Dense D) (di : ∀ x ∈ D, DifferentiableAt ℝ (fun ε => V ε x) 0) (z : J) : Tendsto (fun ε => V ε z) (𝓝 0) (𝓝 (V 0 z)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨x, dx, hx⟩ := Metric.dense_iff.mp de z (η / 3) (by positivity)
  have dx : dist x z < η / 3 := dx
  filter_upwards [Metric.tendsto_nhds.mp (di x hx).continuousAt.tendsto (η / 3) (by positivity)] with ε hε
  have h₁ : dist (V ε z) (V ε x) < η / 3 := by rw [(V ε).dist_map, dist_comm]; exact dx
  have h₂ : dist (V 0 x) (V 0 z) < η / 3 := by rw [(V 0).dist_map]; exact dx
  linarith [dist_triangle4 (V ε z) (V ε x) (V 0 x) (V 0 z)]

/-- A square with a negative factor falls below every limit. -/
theorem square {P B C L : ℝ} (h : ∀ n : ℕ, L ≤ (n : ℝ) ^ 2 * P + n * B + C) : 0 ≤ P := by
  by_contra no
  push_neg at no
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + |C| + |L| + 1) / -P + 1)
  have p : 0 < -P := by linarith
  have h₁ : (|B| + |C| + |L| + 1) / -P < n := by linarith
  rw [div_lt_iff₀ p] at h₁
  have n1 : 1 ≤ (n : ℝ) := by
    have : 0 ≤ (|B| + |C| + |L| + 1) / -P := by positivity
    linarith
  have := h n
  nlinarith [le_abs_self B, le_abs_self C, neg_abs_le L, abs_nonneg B, abs_nonneg C, abs_nonneg L]

/-- **A lowest energy makes the energy without quantum theory positive.** Let motions `V ε` turn the question `h` about a free field into the question `θ ε h`. Let the energy of all states of a dense set, out of which the questions do not lead, stay above one limit `m`. Then for all `h` and `k` the number `σ (θ ε h) k` changes at a rate, and for `k = h` the rate is not negative. For a field the rate for `k = h` is the energy which the wave `h` has without quantum theory. -/
theorem positive [Nontrivial J] (w : Weyl W σ) {θ : ℝ → K →ₗ[ℝ] K} (θ0 : ∀ h, θ 0 h = h) {V : ℝ → J ≃ₗᵢ[ℂ] J} (V0 : ∀ x, V 0 x = x) (mv : ∀ ε h x, V ε (W h x) = W (θ ε h) (V ε x)) {D : Set J} (de : Dense D) (stay : ∀ h, ∀ x ∈ D, W h x ∈ D) (di : ∀ x ∈ D, DifferentiableAt ℝ (fun ε => V ε x) 0) {m : ℝ} (low : ∀ x ∈ D, ∀ v, HasDerivAt (fun ε => V ε x) v 0 → m * ‖x‖ ^ 2 ≤ (⟪x, -I • v⟫_ℂ).re) (h k : K) :
    ∃ d, HasDerivAt (fun ε => σ (θ ε h) k) d 0 ∧ (h = k → 0 ≤ d) := by
  have cV : ∀ z, Tendsto (fun ε => V ε z) (𝓝 0) (𝓝 z) := fun z => by have := strong de di z; rwa [V0] at this
  -- The moved questions do not jump.
  have cW : ∀ h z, Tendsto (fun ε => W (θ ε h) z) (𝓝 0) (𝓝 (W (θ 0 h) z)) := fun h z => by
    rw [θ0, tendsto_iff_norm_sub_tendsto_zero]
    have a := (tendsto_iff_norm_sub_tendsto_zero.mp (cV z)).add (tendsto_iff_norm_sub_tendsto_zero.mp (cV (W h z)))
    rw [add_zero] at a
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ε => ?_) a
    have e : W (θ ε h) z = V ε (W h ((V ε).symm z)) := by rw [mv, (V ε).apply_symm_apply]
    have e' : W (θ ε h) z - W h z = V ε (W h ((V ε).symm z - z)) + (V ε (W h z) - W h z) := by rw [e, map_sub, map_sub]; abel
    rw [e']
    refine (norm_add_le _ _).trans (add_le_add_right (le_of_eq ?_) _)
    rw [(V ε).norm_map, (W h).norm_map, ← (V ε).norm_map, map_sub, (V ε).apply_symm_apply, norm_sub_rev]
  have dW : ∀ h, ∀ y ∈ D, ∃ a, HasDerivAt (fun ε => W (θ ε h) y) a 0 := fun h y hy => by
    have := carry_back (U := fun ε => W (θ ε h)) (cW h) (di y hy).hasDerivAt (((di _ (stay h y hy)).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun ε => (mv ε h y).symm))
    simp only [V0] at this
    exact ⟨_, this⟩
  obtain ⟨y₀, y₀0⟩ := exists_ne (0 : J)
  obtain ⟨y, hy, yD⟩ := de.inter_open_nonempty {0}ᶜ isOpen_compl_singleton ⟨y₀, y₀0⟩
  have hy : y ≠ 0 := hy
  -- The phases of the disturbance change at a rate.
  have phase : ∀ h k, ∃ c, HasDerivAt (fun ε => exp (I * (2 * σ (θ ε h) k : ℝ))) c 0 := fun h k => by
    obtain ⟨a, ha⟩ := dW h y yD
    obtain ⟨b, hb⟩ := dW h _ (stay k y yD)
    let z : ℝ → J := fun ε => W k (W (θ ε h) y)
    have hz : HasDerivAt z (W k a) 0 := ((W k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ ha
    have nz : ⟪z 0, z 0⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun e => hy ((W _).map_eq_zero_iff.mp ((W k).map_eq_zero_iff.mp e))
    have p₁ : HasDerivAt (fun ε => ⟪z 0, W (θ ε h) (W k y)⟫_ℂ) ⟪z 0, b⟫_ℂ 0 := ((innerSL ℂ (z 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hb
    have p₂ : HasDerivAt (fun ε => ⟪z 0, z ε⟫_ℂ) ⟪z 0, W k a⟫_ℂ 0 := ((innerSL ℂ (z 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hz
    refine ⟨_, (p₁.div p₂ nz).congr_of_eventuallyEq ?_⟩
    filter_upwards [p₂.continuousAt.eventually_ne nz] with ε hε
    show _ = ⟪z 0, W (θ ε h) (W k y)⟫_ℂ / ⟪z 0, z ε⟫_ℂ
    rw [w.swap, inner_smul_right, mul_div_assoc, div_self hε, mul_one]
  have cont : ∀ h k, Tendsto (fun ε => σ (θ ε h) k - σ h k) (𝓝 0) (𝓝 0) := fun h k => settle fun t => by
    obtain ⟨c, hc⟩ := phase h ((t / 2) • k)
    have := hc.continuousAt.tendsto.mul_const (exp (-(I * (t * σ h k : ℝ))))
    simp only [θ0, ← exp_add, map_smul, smul_eq_mul] at this
    refine (this.congr fun ε => ?_).trans (le_of_eq ?_)
    · congr 1; push_cast; ring
    · congr 1
      rw [← exp_zero]; congr 1; push_cast; ring
  have rate : ∀ h k, ∃ d, HasDerivAt (fun ε => σ (θ ε h) k) d 0 := fun h k => by
    obtain ⟨c, hc⟩ := phase h k
    obtain ⟨d, hd⟩ := angle (f := fun ε => 2 * (σ (θ ε h) k - σ h k)) (by show 2 * (σ (θ 0 h) k - σ h k) = 0; rw [θ0, sub_self, mul_zero]) (by simpa using (cont h k).const_mul 2)
      ((hc.mul_const (exp (-(I * (2 * σ h k : ℝ))))).congr_of_eventuallyEq (Eventually.of_forall fun ε => by
        show exp (I * (2 * (σ (θ ε h) k - σ h k) : ℝ)) = exp (I * (2 * σ (θ ε h) k : ℝ)) * exp (-(I * (2 * σ h k : ℝ)))
        rw [← exp_add]; congr 1; push_cast; ring))
    refine ⟨d / 2, ((hd.div_const 2).add_const (σ h k)).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)⟩
    show σ (θ ε h) k = 2 * (σ (θ ε h) k - σ h k) / 2 + σ h k
    ring
  -- The change `θ ε g - g` of a question is itself a small kick.
  have small : ∀ g ε (z : J), W (θ ε g - g) z = exp (I * (σ (θ ε g) g : ℝ)) • W (θ ε g) (W (-g) z) := fun g ε z => by
    rw [sub_eq_add_neg, w.sum, map_neg, ofReal_neg, mul_neg, neg_neg]
  have cp : ∀ g, Tendsto (fun ε => exp (I * (σ (θ ε g) g : ℝ))) (𝓝 0) (𝓝 1) := fun g => by
    obtain ⟨d, hd⟩ := rate g g
    have := ((continuous_exp.comp (continuous_const.mul continuous_ofReal) : Continuous fun x : ℝ => exp (I * x)).tendsto _).comp hd.continuousAt.tendsto
    simpa only [Function.comp_def, θ0, w.self, ofReal_zero, mul_zero, exp_zero] using this
  have cB : ∀ g z, Tendsto (fun ε => W (θ ε g - g) z) (𝓝 0) (𝓝 (W (θ 0 g - g) z)) := fun g z => by
    have := (cp g).smul (cW g (W (-g) z))
    rw [small, θ0, w.self, ofReal_zero, mul_zero, exp_zero]
    rw [θ0] at this
    exact this.congr fun ε => (small g ε z).symm
  obtain ⟨p, hp⟩ := rate h k
  refine ⟨p, hp, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ : ∃ z, HasDerivAt (fun ε => W (θ ε h - h) y) z 0 := by
    obtain ⟨a, ha⟩ := dW h _ (stay (-h) y yD)
    have e : HasDerivAt (fun ε => exp (I * (σ (θ ε h) h : ℝ))) _ 0 := (hp.ofReal_comp.const_mul I).cexp
    exact ⟨_, (e.smul ha).congr_of_eventuallyEq (Eventually.of_forall fun ε => small h ε y)⟩
  have many : ∀ n : ℕ, HasDerivAt (fun ε => W (θ ε (n • h) - n • h) y) ((n : ℝ) • z) 0 := fun n => by
    induction n with
    | zero =>
      simp only [zero_smul, map_zero, sub_zero, w.zero, Nat.cast_zero]
      exact hasDerivAt_const _ _
    | succ n ih =>
      have := carry_on (U := fun ε => W (θ ε h - h)) (cB h) ih (a := z) (by simpa only [θ0, sub_self, w.zero] using hz)
      simp only [θ0, sub_self, w.zero] at this
      have e : ((n + 1 : ℕ) : ℝ) • z = z + (n : ℝ) • z := by rw [Nat.cast_succ, add_smul, one_smul, add_comm]
      rw [e]
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
      show W (θ ε ((n + 1) • h) - (n + 1) • h) y = W (θ ε h - h) (W (θ ε (n • h) - n • h) y)
      rw [w.add, map_nsmul, map_nsmul, ← smul_sub, ← smul_sub, map_nsmul, w.self, smul_zero, ofReal_zero, mul_zero, exp_zero, one_smul, succ_nsmul']
  set b := deriv (fun ε => V ε y) 0
  have hb : HasDerivAt (fun ε => V ε y) b 0 := (di y yD).hasDerivAt
  have key : ∀ n : ℕ, m * ‖y‖ ^ 2 ≤ (n : ℝ) ^ 2 * (p * ‖y‖ ^ 2) + n * (⟪y, -I • z⟫_ℂ).re + (⟪y, -I • b⟫_ℂ).re := fun n => by
    have e₁ := carry_on (U := fun ε => W (θ ε (n • h) - n • h)) (cB (n • h)) hb (a := (n : ℝ) • z) (by simpa only [V0] using many n)
    simp only [θ0, sub_self, w.zero] at e₁
    have e₂ : HasDerivAt (fun ε => W (n • h) (W (θ ε (n • h) - n • h) (V ε y))) (W (n • h) ((n : ℝ) • z + b)) 0 := ((W (n • h)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ e₁
    have e₃ : HasDerivAt (fun ε => exp (I * ((n : ℝ) ^ 2 * σ (θ ε h) h : ℝ))) (I * ((n : ℝ) ^ 2 * p : ℝ)) 0 := by
      have := ((hp.const_mul ((n : ℝ) ^ 2)).ofReal_comp.const_mul I).cexp
      simpa only [θ0, w.self, mul_zero, ofReal_zero, exp_zero, one_mul] using this
    have e₄ := e₃.smul e₂
    simp only [θ0, sub_self, w.zero, w.self, mul_zero, ofReal_zero, exp_zero, one_smul, V0] at e₄
    have e₅ := low _ (stay (n • h) y yD) _ (e₄.congr_of_eventuallyEq (Eventually.of_forall fun ε => by
      show V ε (W (n • h) y) = exp (I * ((n : ℝ) ^ 2 * σ (θ ε h) h : ℝ)) • W (n • h) (W (θ ε (n • h) - n • h) (V ε y))
      have : θ ε (n • h) = n • h + (θ ε (n • h) - n • h) := by abel
      have sq : σ (n • h) (θ ε (n • h) - n • h) = -((n : ℝ) ^ 2 * σ (θ ε h) h) := by
        rw [map_sub, w.self, sub_zero, w.anti]
        simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
        ring
      rw [mv, w.add, ← this, smul_smul, ← exp_add, sq, ofReal_neg, mul_neg, add_neg_cancel, exp_zero, one_smul]))
    rw [(W (n • h)).norm_map] at e₅
    refine e₅.trans (le_of_eq ?_)
    have e₆ : -I • (W (n • h) ((n : ℝ) • z + b) + (I * ((n : ℝ) ^ 2 * p : ℝ)) • W (n • h) y) = W (n • h) (((n : ℝ) : ℂ) • (-I • z) + -I • b + (((n : ℝ) ^ 2 * p : ℝ) : ℂ) • y) := by
      have c : -I * (I * (((n : ℝ) ^ 2 * p : ℝ) : ℂ)) = (((n : ℝ) ^ 2 * p : ℝ) : ℂ) := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
      rw [← Complex.coe_smul (n : ℝ) z]
      simp only [map_add, map_smul, smul_add, smul_smul]
      rw [c, mul_comm (-I)]
    have n2 : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [e₆, (W (n • h)).inner_map_map, inner_add_right, inner_add_right, inner_smul_right y (-I • z) ((n : ℝ) : ℂ), inner_smul_right y y (((n : ℝ) ^ 2 * p : ℝ) : ℂ), n2, add_re, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re]
    ring
  exact nonneg_of_mul_nonneg_left (square key) (by positivity)

/-- A rate at the time `s`, with the time counted from `s` on. -/
theorem shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {v : F} {s : ℝ} (hf : HasDerivAt (fun ε => f (s + ε)) v 0) : HasDerivAt f v s := by
  have := HasDerivAt.comp_sub_const (f := fun ε => f (s + ε)) s s (by rwa [sub_self])
  simpa only [add_sub_cancel] using this

open Upward in
/-- **What `later` says about a free field.** On every occasion `r` the same questions `q` are asked, and `ι r q` says with which weights the field is asked for then. If the occasion `b` is later than `a`, by the energies of the questions alone, then there is a way of occasions from `a` to `b` on which the energy without quantum theory has a rate for any two questions and is never negative for one question. -/
theorem forward {R : Type*} [Nontrivial J] (w : Weyl W σ) {ι : R → K ≃ₗ[ℝ] K} {a b : R} (h : Later (fun r q => (W (ι r q)).toContinuousLinearEquiv.toContinuousLinearMap) a b) :
    ∃ c : ℝ → R, c 0 = a ∧ c 1 = b ∧ ∀ s q q', ∃ d, HasDerivAt (fun t => σ (ι (c t) q) (ι (c s) q')) d s ∧ (q = q' → 0 ≤ d) := by
  obtain ⟨c, V, D, ca, cb, none, mv, de, stay, di, m, hm⟩ := h
  have mv : ∀ s q x, V s (W (ι a q) x) = W (ι (c s) q) (V s x) := mv
  have stay : ∀ q, ∀ x ∈ D, W (ι a q) x ∈ D := stay
  refine ⟨c, ca, cb, fun s q q' => ?_⟩
  have shift' : ∀ {f : ℝ → J} {v : J}, HasDerivAt f v s → HasDerivAt (fun ε => f (s + ε)) v 0 := fun {f v} hf => HasDerivAt.comp_const_add s 0 (by rwa [add_zero])
  have at_s : ∀ k, ∃ q, ι (c s) q = k := fun k => ⟨(ι (c s)).symm k, (ι (c s)).apply_symm_apply k⟩
  obtain ⟨d, hd, d0⟩ := positive w (θ := fun ε => ((ι (c s)).symm.trans (ι (c (s + ε)))).toLinearMap) (V := fun ε => (V s).symm.trans (V (s + ε))) (D := V s '' D) (m := m)
    (fun h => by show ι (c (s + 0)) ((ι (c s)).symm h) = h; rw [add_zero, (ι (c s)).apply_symm_apply])
    (fun x => by show V (s + 0) ((V s).symm x) = x; rw [add_zero, (V s).apply_symm_apply])
    (fun ε h x => by
      obtain ⟨q, rfl⟩ := at_s h
      show V (s + ε) ((V s).symm (W (ι (c s) q) x)) = W (ι (c (s + ε)) ((ι (c s)).symm (ι (c s) q))) (V (s + ε) ((V s).symm x))
      have : (V s).symm (W (ι (c s) q) x) = W (ι a q) ((V s).symm x) := (V s).injective (by rw [(V s).apply_symm_apply, mv, (V s).apply_symm_apply])
      rw [this, mv, (ι (c s)).symm_apply_apply])
    ((V s).surjective.denseRange.dense_image (V s).continuous de)
    (by
      rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨q, rfl⟩ := at_s h
      exact ⟨W (ι a q) x, stay q x hx, mv s q x⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      show DifferentiableAt ℝ (fun ε => V (s + ε) ((V s).symm (V s x))) 0
      simp only [(V s).symm_apply_apply]
      exact (shift' (di x hx s).hasDerivAt).differentiableAt)
    (by
      rintro _ ⟨x, hx, rfl⟩ v hv
      have hv : HasDerivAt (fun ε => V (s + ε) ((V s).symm (V s x))) v 0 := hv
      simp only [(V s).symm_apply_apply] at hv
      rw [(V s).norm_map]
      exact hm x hx s v (shift hv))
    (ι (c s) q) (ι (c s) q')
  refine ⟨d, shift ?_, fun e => d0 (congrArg _ e)⟩
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
  show σ (ι (c (s + ε)) q) (ι (c s) q') = σ (ι (c (s + ε)) ((ι (c s)).symm (ι (c s) q))) (ι (c s) q')
  rw [(ι (c s)).symm_apply_apply]

#print axioms settle
#print axioms positive
#print axioms forward
end Kicks
