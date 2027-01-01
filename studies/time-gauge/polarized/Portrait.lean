import Fading
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **States and their portraits.** A system with finitely many modes has a complex number for each mode as its classical state. The file builds the quantum states of this system as functions of the classical states: the portrait of a quantum state. The size of the portrait squared is a probability. A classical observable `F` gives an operator: multiply the portrait by `F`, and go back to the nearest portrait. -/
namespace Portrait
open MeasureTheory Filter Topology Fading
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The measure on the classical states, so that the bell curve has the sum one. -/
noncomputable def area (ι : Type*) [Fintype ι] : Measure (ι → ℂ) := ENNReal.ofReal (mass ι)⁻¹ • volume

theorem area_sum (f : (ι → ℂ) → ℂ) : ∫ z, f z ∂(area ι) = ((mass ι)⁻¹ : ℝ) * ∫ z, f z := by
  rw [area, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr mass_pos.le), Complex.real_smul]

theorem area_integrable {E : Type*} [NormedAddCommGroup E] {f : (ι → ℂ) → E} (h : Integrable f) : Integrable f (area ι) := h.smul_measure ENNReal.ofReal_ne_top

theorem curve_area (p q : ι → ℂ) : ∫ z, curve p q z ∂(area ι) = Complex.exp (∑ k, p k * q k) := by
  rw [area_sum, curve_sum, mul_comm, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ mass_pos.ne', Complex.ofReal_one, mul_one]

/-- **The portrait of the quantum state that is as near as possible to the classical state `w`.** -/
noncomputable def bell (w z : ι → ℂ) : ℂ := Complex.exp (∑ k, z k * conj (w k) - (square z + square w) / 2)

theorem bell_flows (w : ι → ℂ) : Continuous (bell w) := by
  have := square_flows (ι := ι)
  unfold bell
  fun_prop

theorem bell_joint : Continuous fun x : (ι → ℂ) × (ι → ℂ) => bell x.1 x.2 := by
  have := square_flows (ι := ι)
  unfold bell
  fun_prop

/-- Two of these portraits together are one bell curve. -/
theorem bells (w v z : ι → ℂ) : conj (bell w z) * bell v z = Complex.exp (-((square w + square v) / 2)) * curve (fun k => conj (v k)) w z := by
  rw [bell, bell, curve, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_sum, map_mul, map_div₀, map_add, Complex.conj_conj, Complex.conj_ofReal, map_ofNat, Finset.sum_add_distrib]
  have a : ∑ k, conj (z k) * w k = ∑ k, w k * conj (z k) := Finset.sum_congr rfl fun k _ => mul_comm _ _
  have b : ∑ k, z k * conj (v k) = ∑ k, conj (v k) * z k := Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [a, b]
  ring

theorem square_sub (z w : ι → ℂ) : square (z - w) = square z + square w - 2 * (∑ k, z k * conj (w k)).re := by
  rw [square, square, square, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **It falls off with the distance.** -/
theorem bell_size (w z : ι → ℂ) : ‖bell w z‖ ^ 2 = Real.exp (-square (z - w)) := by
  rw [bell, Complex.norm_exp, ← Real.exp_nat_mul, square_sub]
  congr 1
  rw [Complex.sub_re, show ((square z : ℂ) + square w) / 2 = (((square z + square w) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  push_cast
  ring

theorem flat_square : Integrable (fun z : ι → ℂ => (1 + ‖z‖) ^ 2 * Real.exp (-square z)) := by
  refine (fades.const_mul (Real.exp ((pull (0 : ι → ℂ) 0 + 3) ^ 2 / 4))).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have := square_flows (ι := ι)
    exact (by fun_prop : Continuous fun z : ι → ℂ => (1 + ‖z‖) ^ 2 * Real.exp (-square z)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have h := curve_fast (0 : ι → ℂ) 0 z
    rwa [curve_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h

/-- A function that grows at most linearly, times such a portrait, has a finite sum of squares. -/
theorem bell_square (w : ι → ℂ) {f : (ι → ℂ) → ℂ} (cf : Continuous f) {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B * (1 + ‖z‖)) : MemLp (fun z => f z * bell w z) 2 (area ι) := by
  refine (memLp_two_iff_integrable_sq_norm (cf.mul (bell_flows w)).aestronglyMeasurable).mpr (area_integrable ?_)
  have h := ((flat_square (ι := ι)).comp_sub_right w).const_mul ((B * (1 + ‖w‖)) ^ 2)
  refine h.mono' ((cf.mul (bell_flows w)).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, bell_size]
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf 0)) (by positivity)
  have a : ‖f z‖ ≤ B * (1 + ‖w‖) * (1 + ‖z - w‖) := by
    refine (hf z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ B0
    have := norm_sub_norm_le z w
    nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg (z - w))]
  calc _ ≤ (B * (1 + ‖w‖) * (1 + ‖z - w‖)) ^ 2 * Real.exp (-square (z - w)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a 2) (Real.exp_pos _).le
    _ = _ := by ring

theorem bell_in (w : ι → ℂ) : MemLp (bell w) 2 (area ι) := by
  have h := bell_square w (f := fun _ => 1) continuous_const (B := 1) fun z => by rw [norm_one, one_mul]; linarith [norm_nonneg z]
  simpa only [one_mul] using h

/-- All functions on the classical states with a finite sum of squares. -/
noncomputable abbrev Canvas (ι : Type*) [Fintype ι] := Lp ℂ 2 (area ι)

noncomputable def drawn (w : ι → ℂ) : Canvas ι := (bell_in w).toLp

/-- **The quantum states.** They are all functions that come from superpositions of the portraits `bell w`. -/
noncomputable def room (ι : Type*) [Fintype ι] : Submodule ℂ (Canvas ι) := (Submodule.span ℂ (Set.range (drawn (ι := ι)))).topologicalClosure

noncomputable abbrev State (ι : Type*) [Fintype ι] := room ι

noncomputable instance : CompleteSpace (State ι) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The state `bell w`. -/
noncomputable def point (w : ι → ℂ) : State ι := ⟨drawn w, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, rfl⟩)⟩

/-- **The portrait of a state.** -/
noncomputable def look (x : State ι) (w : ι → ℂ) : ℂ := ⟪point w, x⟫_ℂ

/-- The overlap of a vector with itself is the square of its length. -/
theorem own {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem field_inner (f g : Canvas ι) : ⟪f, g⟫_ℂ = ∫ z, conj (f z) * g z ∂(area ι) := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show ⟪f z, g z⟫_ℂ = _
  rw [RCLike.inner_apply, mul_comm]

theorem drawn_inner (w : ι → ℂ) (g : Canvas ι) : ⟪drawn w, g⟫_ℂ = ∫ z, conj (bell w z) * g z ∂(area ι) := by
  rw [field_inner]
  refine integral_congr_ae ?_
  filter_upwards [(bell_in w).coeFn_toLp] with z hz
  show conj (drawn w z) * _ = _
  rw [show drawn w z = bell w z from hz]

theorem drawn_drawn (w v : ι → ℂ) : ⟪drawn w, drawn v⟫_ℂ = bell v w := by
  rw [drawn_inner]
  have e : ∫ z, conj (bell w z) * drawn v z ∂(area ι) = ∫ z, Complex.exp (-((square w + square v) / 2)) * curve (fun k => conj (v k)) w z ∂(area ι) := by
    refine integral_congr_ae ?_
    filter_upwards [(bell_in v).coeFn_toLp] with z hz
    rw [show drawn v z = bell v z from hz, bells]
  rw [e, integral_const_mul, curve_area, ← Complex.exp_add, bell]
  congr 1
  rw [show ∑ k, conj (v k) * w k = ∑ k, w k * conj (v k) from Finset.sum_congr rfl fun k _ => mul_comm _ _]
  ring

/-- **The portrait is the state.** -/
theorem look_is (x : State ι) : (x : Canvas ι) =ᵐ[area ι] look x := by
  have all : ∀ x ∈ room ι, x =ᵐ[area ι] fun w => ⟪drawn w, x⟫_ℂ := by
    let L : Submodule ℂ (Canvas ι) := {
      carrier := {x | x =ᵐ[area ι] fun w => ⟪drawn w, x⟫_ℂ}
      add_mem' := fun {x y} hx hy => by
        filter_upwards [hx, hy, Lp.coeFn_add x y] with z h1 h2 h3
        rw [h3, Pi.add_apply, h1, h2, inner_add_right]
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (area ι)] with z h
        rw [h, inner_zero_right]; rfl
      smul_mem' := fun a x hx => by
        filter_upwards [hx, Lp.coeFn_smul a x] with z h1 h2
        rw [h2, Pi.smul_apply, h1, inner_smul_right, smul_eq_mul] }
    have cl : IsClosed (L : Set (Canvas ι)) := by
      refine isClosed_of_closure_subset fun x hx => ?_
      obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp hx
      obtain ⟨n, _, hn⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
      have a := ae_all_iff.mpr fun j => hu j
      show x =ᵐ[area ι] _
      filter_upwards [hn, a] with z h1 h2
      have h3 : Tendsto (fun j => ⟪drawn z, u (n j)⟫_ℂ) atTop (𝓝 ⟪drawn z, x⟫_ℂ) := by
        have s := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
        exact tendsto_const_nhds.inner (lim.comp (by assumption : StrictMono n).tendsto_atTop)
      exact tendsto_nhds_unique (h1.congr fun j => h2 (n j)) h3
    refine fun x hx => (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) cl) hx
    rintro _ ⟨w, rfl⟩
    show drawn w =ᵐ[area ι] _
    filter_upwards [(bell_in w).coeFn_toLp] with z hz
    rw [drawn_drawn]
    exact hz
  exact all x x.2

theorem drawn_apart (v w : ι → ℂ) : ‖drawn v - drawn w‖ ^ 2 = 2 - 2 * (bell v w).re := by
  have one : ∀ v : ι → ℂ, bell v v = 1 := fun v => by rw [bell, ← square_conj, show (square v : ℂ) - ((square v : ℂ) + square v) / 2 = 0 by ring, Complex.exp_zero]
  have size : ∀ v : ι → ℂ, ‖drawn v‖ ^ 2 = 1 := fun v => by
    have h := own (drawn v)
    rw [drawn_drawn, one] at h
    exact (Complex.ofReal_eq_one.mp h.symm)
  have c : (⟪drawn v, drawn w⟫_ℂ).re = (bell v w).re := by rw [← inner_conj_symm, drawn_drawn, Complex.conj_re]
  have a := norm_sub_sq (𝕜 := ℂ) (drawn v) (drawn w)
  rw [size, size] at a
  rw [a, ← c]
  show 1 - 2 * (⟪drawn v, drawn w⟫_ℂ).re + 1 = _
  ring

theorem drawn_flows : Continuous (drawn (ι := ι)) := by
  refine continuous_iff_continuousAt.mpr fun w => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous fun v : ι → ℂ => bell v w := by
    have := square_flows (ι := ι)
    unfold bell
    fun_prop
  have c : Continuous fun v : ι → ℂ => 2 - 2 * (bell v w).re := continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp h))
  have z : 2 - 2 * (bell w w).re = 0 := by rw [bell, ← square_conj, show (square w : ℂ) - ((square w : ℂ) + square w) / 2 = 0 by ring, Complex.exp_zero, Complex.one_re, mul_one, sub_self]
  have l : Tendsto (fun v : ι → ℂ => √(2 - 2 * (bell v w).re)) (𝓝 w) (𝓝 0) := by
    have s := (c.tendsto w).sqrt
    rwa [z, Real.sqrt_zero] at s
  refine l.congr fun v => ?_
  rw [← drawn_apart, Real.sqrt_sq (norm_nonneg _)]

theorem look_flows (x : State ι) : Continuous (look x) := drawn_flows.inner continuous_const

/-- The overlap of two states is the overlap of their portraits. -/
theorem state_inner (x y : State ι) : ⟪x, y⟫_ℂ = ∫ z, conj (look x z) * look y z ∂(area ι) := by
  show ⟪(x : Canvas ι), (y : Canvas ι)⟫_ℂ = _
  rw [field_inner]
  refine integral_congr_ae ?_
  filter_upwards [look_is x, look_is y] with z h1 h2
  rw [h1, h2]

/-- **The probability**: the squares of the portrait add up to the square of the length. -/
theorem state_norm (x : State ι) : ‖x‖ ^ 2 = ∫ z, ‖look x z‖ ^ 2 ∂(area ι) := by
  have h := own x
  rw [state_inner] at h
  have e : ∫ z, conj (look x z) * look x z ∂(area ι) = ((∫ z, ‖look x z‖ ^ 2 ∂(area ι) : ℝ) : ℂ) := by
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans integral_ofReal
    show _ = ((‖look x z‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [e] at h
  exact (Complex.ofReal_inj.mp h).symm

theorem look_in (x : State ι) : MemLp (look x) 2 (area ι) := (Lp.memLp (x : Canvas ι)).ae_eq (look_is x)

theorem look_square (x : State ι) : Integrable (fun z => ‖look x z‖ ^ 2) (area ι) := (look_in x).integrable_norm_pow two_ne_zero

#print axioms area_sum
#print axioms area_integrable
#print axioms curve_area
#print axioms bell_flows
#print axioms bell_joint
#print axioms bells
#print axioms square_sub
#print axioms bell_size
#print axioms flat_square
#print axioms bell_square
#print axioms bell_in
#print axioms own
#print axioms field_inner
#print axioms drawn_inner
#print axioms drawn_drawn
#print axioms look_is
#print axioms drawn_apart
#print axioms drawn_flows
#print axioms look_flows
#print axioms state_inner
#print axioms state_norm
#print axioms look_in
#print axioms look_square
end Portrait
