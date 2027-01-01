import OneTime
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Group.FunctionSeries

/- **A clock whose energy has a lowest value is never exact.**

Matter and light have an energy with a lowest value (`Floor`, `has_floor`). Take such a clock and a mark on its dial. If there is an interval of time, however short, during which the mark is surely not shown, then the mark is not shown at any time (`never_seen`). So no state of the clock shows one mark for sure during one interval and another mark that excludes it during another interval (`never_exact`). And if "yes" now and "yes" later exclude each other for all later times of an interval, then the answer is never "yes" (`no_marks`). A clock made of matter or light always has some chance to show a wrong time, or its marks do not exclude each other at all times.

This is known. Pauli remarked it in 1933. Hegerfeldt (1998) and Unruh and Wald (1989) have sharper forms. It is proved here because the next step needs it: inside of a black hole the size of the sphere is a clock with exact marks (`Insidehole.story`). That is no contradiction. The energy that belongs to this size has no lowest value, because the energy of space can be negative.

The proof: the chance amplitude for a mark is the edge of a function of complex time that is differentiable below the real line (`levels`). If it is zero for a while on the edge, it is zero everywhere (`silent`). For this, multiply the function with itself three times, each time turned by a quarter around a point near the edge. The product is zero on all four sides of a square, so it is zero in the middle (`square`).

What this does not say: how large the error must be. A clock with many quanta can be as good as one likes. -/
namespace Neverexact
open scoped InnerProductSpace ComplexConjugate Topology
open Set Filter Complex OneTime

/-- A function on a square that is zero on the whole edge is zero in the middle. -/
theorem square {g : ℂ → ℂ} {δ : ℝ} (d0 : 0 < δ) (cont : ContinuousOn g (Icc (-δ) δ ×ℂ Icc (-δ) δ)) (diff : ∀ z ∈ Ioo (-δ) δ ×ℂ Ioo (-δ) δ, DifferentiableAt ℂ g z)
    (edge : ∀ z ∈ Icc (-δ) δ ×ℂ Icc (-δ) δ, |z.re| = δ ∨ |z.im| = δ → g z = 0) : g 0 = 0 := by
  have mid : (0 : ℂ) ∈ Ioo (-δ) δ ×ℂ Ioo (-δ) δ := by simp [mem_reProdIm, d0]
  have le : -δ ≤ δ := by linarith
  have nb : Icc (-δ) δ ×ℂ Icc (-δ) δ ∈ 𝓝 (0 : ℂ) :=
    mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds mid) fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g 0) ⟨-δ, -δ⟩ ⟨δ, δ⟩ {0} (countable_singleton 0)
    (by
      simp only [uIcc_of_le le]
      exact (continuousOn_dslope nb).mpr ⟨cont, diff 0 mid⟩)
    (fun z hz => by
      simp only [min_eq_left le, max_eq_right le] at hz
      exact (differentiableAt_dslope_of_ne hz.2).mpr (diff z hz.1))
  have on : ∀ z ∈ Icc (-δ) δ ×ℂ Icc (-δ) δ, |z.re| = δ ∨ |z.im| = δ → dslope g 0 z = -g 0 * z⁻¹ := fun z hz h => by
    have z0 : z ≠ 0 := by
      rintro rfl
      rcases h with h | h <;> simp at h <;> linarith
    rw [dslope_of_ne _ z0, slope_def_field, edge z hz h]
    rw [sub_zero, zero_sub, div_eq_mul_inv]
  have ad : |δ| = δ := abs_of_pos d0
  have e1 : ∫ x in (-δ)..δ, dslope g 0 (x + (-δ : ℝ) * I) = ∫ x in (-δ)..δ, -g 0 * ((x : ℂ) + (-δ : ℝ) * I)⁻¹ := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le le] at hx
    exact on _ (by simp [mem_reProdIm, hx.1, hx.2, d0.le]) (Or.inr (by simp [ad]))
  have e2 : ∫ x in (-δ)..δ, dslope g 0 (x + (δ : ℝ) * I) = ∫ x in (-δ)..δ, -g 0 * ((x : ℂ) + (δ : ℝ) * I)⁻¹ := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le le] at hx
    exact on _ (by simp [mem_reProdIm, hx.1, hx.2, d0.le]) (Or.inr (by simp [ad]))
  have e3 : ∫ y in (-δ)..δ, dslope g 0 ((δ : ℝ) + y * I) = ∫ y in (-δ)..δ, -g 0 * ((δ : ℝ) + (y : ℂ) * I)⁻¹ := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le le] at hx
    exact on _ (by simp [mem_reProdIm, hx.1, hx.2, d0.le]) (Or.inl (by simp [ad]))
  have e4 : ∫ y in (-δ)..δ, dslope g 0 ((-δ : ℝ) + y * I) = ∫ y in (-δ)..δ, -g 0 * ((-δ : ℝ) + (y : ℂ) * I)⁻¹ := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le le] at hx
    exact on _ (by simp [mem_reProdIm, hx.1, hx.2, d0.le]) (Or.inl (by simp [ad]))
  simp only at key
  rw [e1, e2, e3, e4] at key
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul] at key
  have n1 : ∀ x : ℝ, (x : ℂ) + (-δ : ℝ) * I ≠ 0 := fun x h => by have := congrArg Complex.im h; simp at this; linarith
  have n2 : ∀ x : ℝ, (x : ℂ) + (δ : ℝ) * I ≠ 0 := fun x h => by have := congrArg Complex.im h; simp at this; linarith
  have n3 : ∀ x : ℝ, ((δ : ℝ) : ℂ) + (x : ℂ) * I ≠ 0 := fun x h => by have := congrArg Complex.re h; simp at this; linarith
  have n4 : ∀ x : ℝ, ((-δ : ℝ) : ℂ) + (x : ℂ) * I ≠ 0 := fun x h => by have := congrArg Complex.re h; simp at this; linarith
  have i1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (-δ : ℝ) * I)⁻¹) MeasureTheory.volume (-δ) δ := (Continuous.inv₀ (by fun_prop) n1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (δ : ℝ) * I)⁻¹) MeasureTheory.volume (-δ) δ := (Continuous.inv₀ (by fun_prop) n2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x : ℝ => (((δ : ℝ) : ℂ) + (x : ℂ) * I)⁻¹) MeasureTheory.volume (-δ) δ := (Continuous.inv₀ (by fun_prop) n3).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun x : ℝ => (((-δ : ℝ) : ℂ) + (x : ℂ) * I)⁻¹) MeasureTheory.volume (-δ) δ := (Continuous.inv₀ (by fun_prop) n4).intervalIntegrable _ _
  have all : (∫ x in (-δ)..δ, ((x : ℂ) + (-δ : ℝ) * I)⁻¹) - (∫ x in (-δ)..δ, ((x : ℂ) + (δ : ℝ) * I)⁻¹) + I * (∫ x in (-δ)..δ, (((δ : ℝ) : ℂ) + (x : ℂ) * I)⁻¹) - I * (∫ x in (-δ)..δ, (((-δ : ℝ) : ℂ) + (x : ℂ) * I)⁻¹)
      = ((∫ x in (-δ)..δ, 4 * δ / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) (i3.const_mul I),
      ← intervalIntegral.integral_sub ((i1.sub i2).add (i3.const_mul I)) (i4.const_mul I), ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h1 := n1 x
    have h2 := n2 x
    have h3 := n3 x
    have h4 := n4 x
    have h5 : ((x : ℂ) ^ 2 + (δ : ℂ) ^ 2) ≠ 0 := by
      have : x ^ 2 + δ ^ 2 ≠ 0 := by positivity
      exact_mod_cast this
    have p1 : ((x : ℂ) + (-δ : ℝ) * I)⁻¹ = (x + δ * I) / (x ^ 2 + δ ^ 2) := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by simpa using h2)]
      push_cast
      linear_combination (-(δ : ℂ) ^ 2) * I_sq
    have p2 : ((x : ℂ) + (δ : ℝ) * I)⁻¹ = (x - δ * I) / (x ^ 2 + δ ^ 2) := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by simpa [sub_eq_add_neg] using h1)]
      linear_combination (-(δ : ℂ) ^ 2) * I_sq
    have p3 : (((δ : ℝ) : ℂ) + (x : ℂ) * I)⁻¹ = (δ - x * I) / (x ^ 2 + δ ^ 2) := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by intro h; exact n4 x (by push_cast; linear_combination -h))]
      linear_combination (-(x : ℂ) ^ 2) * I_sq
    have p4 : (((-δ : ℝ) : ℂ) + (x : ℂ) * I)⁻¹ = (-δ - x * I) / (x ^ 2 + δ ^ 2) := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by intro h; exact n3 x (by linear_combination -h))]
      push_cast
      linear_combination (-(x : ℂ) ^ 2) * I_sq
    rw [p1, p2, p3, p4]
    push_cast
    field_simp
    ring
  have pos : 0 < ∫ x in (-δ)..δ, 4 * δ / (x ^ 2 + δ ^ 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x _ => by positivity) (by linarith)
    exact (Continuous.div continuous_const (by fun_prop) fun x => by positivity).intervalIntegrable _ _
  have fin : g 0 * (((∫ x in (-δ)..δ, 4 * δ / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) * I) = 0 := by
    rw [← all]
    linear_combination -key
  exact (mul_eq_zero.mp fin).resolve_right (mul_ne_zero (by exact_mod_cast pos.ne') I_ne_zero)

/-- The lower half of the plane with its edge. The edge is the real time. -/
def below : Set ℂ := {z | z.im ≤ 0}

/-- **A function that is silent for a while on the edge is zero.** It is continuous on the lower half of the plane with its edge and differentiable inside. -/
theorem silent {F : ℂ → ℂ} (cont : ContinuousOn F below) (diff : DifferentiableOn ℂ F {z | z.im < 0}) {a b : ℝ} (ab : a < b) (zero : ∀ t ∈ Ioo a b, F (t : ℝ) = 0) : ∀ z ∈ below, F z = 0 := by
  have op : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have small : ∀ (x y : ℝ), 0 < y → a < x - y → x + y < b → F (x - y * I) = 0 := fun x y y0 l r => by
    let c : ℂ := x - y * I
    have cr : c.re = x := by simp [c]
    have ci : c.im = -y := by simp [c]
    let g : ℂ → ℂ := fun w => F (c + w) * F (c + I * w) * F (c - w) * F (c - I * w)
    have low : ∀ w ∈ Icc (-y) y ×ℂ Icc (-y) y, c + w ∈ below ∧ c + I * w ∈ below ∧ c - w ∈ below ∧ c - I * w ∈ below := fun w hw => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [below, mem_setOf_eq, add_im, sub_im, mul_im, I_re, I_im, ci, zero_mul, one_mul, zero_add] <;> linarith
    have low' : ∀ w ∈ Ioo (-y) y ×ℂ Ioo (-y) y, (c + w).im < 0 ∧ (c + I * w).im < 0 ∧ (c - w).im < 0 ∧ (c - I * w).im < 0 := fun w hw => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [add_im, sub_im, mul_im, I_re, I_im, ci, zero_mul, one_mul, zero_add] <;> linarith
    have gc : ContinuousOn g (Icc (-y) y ×ℂ Icc (-y) y) :=
      (((cont.comp (by fun_prop) fun w hw => (low w hw).1).mul (cont.comp (by fun_prop) fun w hw => (low w hw).2.1)).mul (cont.comp (by fun_prop) fun w hw => (low w hw).2.2.1)).mul
        (cont.comp (by fun_prop) fun w hw => (low w hw).2.2.2)
    have dF : ∀ z : ℂ, z.im < 0 → DifferentiableAt ℂ F z := fun z hz => (diff z hz).differentiableAt (op.mem_nhds hz)
    have gd : ∀ w ∈ Ioo (-y) y ×ℂ Ioo (-y) y, DifferentiableAt ℂ g w := fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := low' w hw
      exact ((((dF _ h1).comp w (by fun_prop)).mul ((dF _ h2).comp w (by fun_prop))).mul ((dF _ h3).comp w (by fun_prop))).mul ((dF _ h4).comp w (by fun_prop))
    have real : ∀ z : ℂ, z.im = 0 → a < z.re → z.re < b → F z = 0 := fun z h l r => by
      have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [this]
      exact zero _ ⟨l, r⟩
    have ge : ∀ w ∈ Icc (-y) y ×ℂ Icc (-y) y, |w.re| = y ∨ |w.im| = y → g w = 0 := fun w hw h => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      simp only [g]
      rcases h with h | h <;> rcases (abs_eq y0.le).mp h with h | h
      · rw [real (c + I * w) (by simp [ci, h]) (by simp [cr]; linarith) (by simp [cr]; linarith)]; ring
      · rw [real (c - I * w) (by simp [ci, h]) (by simp [cr]; linarith) (by simp [cr]; linarith)]; ring
      · rw [real (c + w) (by simp [ci, h]) (by simp [cr]; linarith) (by simp [cr]; linarith)]; ring
      · rw [real (c - w) (by simp [ci, h]) (by simp [cr]; linarith) (by simp [cr]; linarith)]; ring
    have := square y0 gc gd ge
    simp only [g, mul_zero, add_zero, sub_zero, mul_eq_zero, or_self] at this
    exact this
  have inside : ∀ z : ℂ, z.im < 0 → F z = 0 := by
    have an : AnalyticOnNhd ℂ F {z | z.im < 0} := diff.analyticOnNhd op
    have pre : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
    let m : ℝ := (a + b) / 2
    let e : ℝ := (b - a) / 4
    have e0 : 0 < e := by simp only [e]; linarith
    have at_ : ((m : ℂ) - e * I).im < 0 := by simp [e0]
    have near : ∀ᶠ z in 𝓝 ((m : ℂ) - e * I), F z = 0 := by
      have o : IsOpen {z : ℂ | z.im < 0 ∧ a < z.re + z.im ∧ z.re - z.im < b} :=
        op.inter ((isOpen_lt continuous_const (continuous_re.add continuous_im)).inter (isOpen_lt (continuous_re.sub continuous_im) continuous_const))
      filter_upwards [o.mem_nhds (show ((m : ℂ) - e * I) ∈ {z : ℂ | z.im < 0 ∧ a < z.re + z.im ∧ z.re - z.im < b} from ⟨at_, by simp [m, e]; linarith, by simp [m, e]; linarith⟩)] with z hz
      have := small z.re (-z.im) (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
      have k : z = (z.re : ℂ) - ((-z.im : ℝ) : ℂ) * I := Complex.ext (by simp) (by simp)
      rw [k]
      exact this
    exact fun z hz => an.eqOn_zero_of_preconnected_of_eventuallyEq_zero pre at_ near hz
  intro z hz
  rcases lt_or_eq_of_le (show z.im ≤ 0 from hz) with h | h
  · exact inside z h
  have t : Tendsto (fun n : ℕ => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝[below] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 (z - ((0 : ℝ) : ℂ) * I)) :=
        tendsto_const_nhds.sub (((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I)
      simpa using this
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      simp only [below, mem_setOf_eq, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, h]
      linarith
  have l := (cont z hz).tendsto.comp t
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr fun n => ?_)
  have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact (inside _ (by simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, h]; linarith)).symm

section clock
variable {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]

/-- **The energy has a lowest value.** `U` is a law. If its energy has a lowest value, each `⟪φ, U t ψ⟫` goes on to all complex times below the real ones, without a break at the edge. Only this is used. -/
def Floor (U : ℝ → C → C) : Prop := ∀ φ ψ : C, ∃ F : ℂ → ℂ, ContinuousOn F below ∧ DifferentiableOn ℂ F {z | z.im < 0} ∧ ∀ t : ℝ, F t = ⟪φ, U t ψ⟫_ℂ

/-- **What is surely not seen for a while is never seen.** `P` is a question. If the answer "yes" has no chance during an interval of time, however short, it has none at any time. -/
theorem never_seen {U : ℝ → C → C} (low : Floor U) {P : C → C} (sym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) {ψ : C} {a b : ℝ} (ab : a < b) (no : ∀ t ∈ Ioo a b, P (U t ψ) = 0) (t : ℝ) : P (U t ψ) = 0 := by
  obtain ⟨F, c, d, e⟩ := low (P (P (U t ψ))) ψ
  have := silent c d ab (fun s hs => by rw [e, sym, no s hs, inner_zero_right]) (t : ℂ) (by simp [below])
  rw [e, sym] at this
  exact inner_self_eq_zero.mp this

/-- **No clock whose energy has a lowest value is exact.** Let two marks exclude each other. In no state is the one mark sure during an interval of time and the other one during another interval. -/
theorem never_exact {U : ℝ → C → C} (low : Floor U) {P Q : C → C} (sym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (apart : ∀ x, P (Q x) = 0) {ψ : C} {a b a' b' : ℝ} (ab' : a' < b')
    (one : ∀ t ∈ Ioo a b, P (U t ψ) = U t ψ) (two : ∀ t ∈ Ioo a' b', Q (U t ψ) = U t ψ) : ∀ t ∈ Ioo a b, U t ψ = 0 := fun t ht => by
  rw [← one t ht]
  exact never_seen low sym ab' (fun s hs => by rw [← two s hs, apart]) t

/-- **Exact marks are never found.** Move a question `P` by the law to the time `s`. If "yes" now and "yes" at `s` exclude each other for all `s` in an interval, then the answer is always "no". -/
theorem no_marks {U : ℝ → C → C} (low : Floor U) (now : ∀ x, U 0 x = x) {P : C → C} (sym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (twice : ∀ x, P (P x) = P x) {a b : ℝ} (ab : a < b) (apart : ∀ s ∈ Ioo a b, ∀ x, P (U s (P x)) = 0) (x : C) : P x = 0 := by
  have := never_seen low sym ab (ψ := P x) (fun s hs => apart s hs x) 0
  rwa [now, twice] at this

/-- One energy above zero at complex times. The distance from a straight line is small, with one bound for all energies. -/
theorem one_level {E η : ℝ} (E0 : 0 ≤ E) (η0 : 0 < η) {z w : ℂ} (hz : z.im ≤ -(2 * η)) (near : ‖w - z‖ ≤ η) :
    ‖cexp (-(I * E) * w) - cexp (-(I * E) * z) - (w - z) * (-(I * E) * cexp (-(I * E) * z))‖ ≤ 6 / η ^ 2 * ‖w - z‖ ^ 2 := by
  have size : ∀ v : ℂ, v.im ≤ -η → ‖cexp (-(I * E) * v)‖ ≤ Real.exp (-(E * η)) := fun v hv => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (-(I * E) * v).re = E * v.im := by simp
    rw [this]
    nlinarith
  have hw : w.im ≤ -η := by
    have := (abs_le.mp ((abs_im_le_norm (w - z)).trans near)).2
    rw [sub_im] at this
    linarith
  have hz' : z.im ≤ -η := by linarith
  have quad : E ^ 2 * Real.exp (-(E * η)) ≤ 2 / η ^ 2 := by
    have q := Real.quadratic_le_exp_of_nonneg (mul_nonneg E0 η0.le)
    rw [Real.exp_neg, le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_nonneg E0 η0.le]
  set r := ‖w - z‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have nE : ‖-(I * (E : ℂ))‖ = E := by rw [norm_neg, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg E0]
  have goal : ∀ k : ℝ, k ≤ 3 * (E * r) ^ 2 * Real.exp (-(E * η)) → k ≤ 6 / η ^ 2 * r ^ 2 := fun k hk => by
    refine hk.trans ?_
    have := mul_le_mul_of_nonneg_left quad (by positivity : 0 ≤ 3 * r ^ 2)
    calc 3 * (E * r) ^ 2 * Real.exp (-(E * η)) = 3 * r ^ 2 * (E ^ 2 * Real.exp (-(E * η))) := by ring
      _ ≤ 3 * r ^ 2 * (2 / η ^ 2) := this
      _ = 6 / η ^ 2 * r ^ 2 := by ring
  refine goal _ ?_
  have ex := (Real.exp_pos (-(E * η))).le
  rcases le_or_gt (E * r) 1 with one | one
  · have e : cexp (-(I * E) * w) - cexp (-(I * E) * z) - (w - z) * (-(I * E) * cexp (-(I * E) * z)) = cexp (-(I * E) * z) * (cexp (-(I * E) * (w - z)) - 1 - -(I * E) * (w - z)) := by
      rw [show -(I * (E : ℂ)) * w = -(I * E) * z + -(I * E) * (w - z) by ring, Complex.exp_add]
      ring
    have n : ‖-(I * (E : ℂ)) * (w - z)‖ = E * r := by rw [norm_mul, nE]
    rw [e, norm_mul]
    have b := Complex.norm_exp_sub_one_sub_id_le (x := -(I * (E : ℂ)) * (w - z)) (by rw [n]; exact one)
    rw [n] at b
    calc _ ≤ Real.exp (-(E * η)) * (E * r) ^ 2 := mul_le_mul (size z hz') b (norm_nonneg _) ex
      _ ≤ _ := by nlinarith [mul_nonneg ex (sq_nonneg (E * r))]
  · have b1 := size w hw
    have b2 := size z hz'
    have b3 : ‖(w - z) * (-(I * E) * cexp (-(I * E) * z))‖ ≤ E * r * Real.exp (-(E * η)) := by
      rw [norm_mul, norm_mul, nE]
      calc r * (E * ‖cexp (-(I * E) * z)‖) = E * r * ‖cexp (-(I * E) * z)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
    have b4 := (norm_sub_le (cexp (-(I * E) * w) - cexp (-(I * E) * z)) ((w - z) * (-(I * E) * cexp (-(I * E) * z)))).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have b5 : 1 ≤ (E * r) ^ 2 := by nlinarith
    have b6 : E * r ≤ (E * r) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right b5 ex, mul_le_mul_of_nonneg_right b6 ex]

/-- **A sum of energies with a lowest one goes on to the complex times below.** -/
theorem levels {a : ℕ → ℂ} (sa : Summable fun n => ‖a n‖) {E : ℕ → ℝ} {m : ℝ} (least : ∀ n, m ≤ E n) :
    ∃ F : ℂ → ℂ, ContinuousOn F below ∧ DifferentiableOn ℂ F {z | z.im < 0} ∧ ∀ t : ℝ, F t = ∑' n, turn (-E n * t) * a n := by
  let e : ℕ → ℝ := fun n => E n - m
  have e0 : ∀ n, 0 ≤ e n := fun n => sub_nonneg.mpr (least n)
  let T : ℕ → ℂ → ℂ := fun n z => a n * cexp (-(I * e n) * z)
  have bT : ∀ n, ∀ z ∈ below, ‖T n z‖ ≤ ‖a n‖ := fun n z hz => by
    have h : z.im ≤ 0 := hz
    have : (-(I * (e n : ℂ)) * z).re = e n * z.im := by simp
    rw [norm_mul, Complex.norm_exp, this]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (e0 n) h))
  refine ⟨fun z => cexp (-(I * m) * z) * ∑' n, T n z, ?_, ?_, fun t => ?_⟩
  · exact (by fun_prop : Continuous fun z : ℂ => cexp (-(I * m) * z)).continuousOn.mul (continuousOn_tsum (fun n => by fun_prop) sa bT)
  · intro z hz
    have hz : z.im < 0 := hz
    have d : DifferentiableAt ℂ (fun z => ∑' n, T n z) z := by
      let η : ℝ := -z.im / 2
      have η0 : 0 < η := by simp only [η]; linarith
      let D : ℕ → ℂ := fun n => a n * (-(I * e n) * cexp (-(I * e n) * z))
      have less : ∀ n, e n * Real.exp (e n * z.im) ≤ 1 / (-z.im) := fun n => by
        have := Real.add_one_le_exp (e n * -z.im)
        have p : 0 < -z.im := by linarith
        rw [show e n * z.im = -(e n * -z.im) by ring, Real.exp_neg, le_div_iff₀ p, mul_assoc, mul_comm _ (-z.im), ← mul_assoc, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have sD : Summable D := by
        refine Summable.of_norm_bounded (sa.mul_right (1 / (-z.im))) fun n => ?_
        have r : (-(I * (e n : ℂ)) * z).re = e n * z.im := by simp
        rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (e0 n), Complex.norm_exp, r]
        exact mul_le_mul_of_nonneg_left (less n) (norm_nonneg _)
      have hd : HasDerivAt (fun z => ∑' n, T n z) (∑' n, D n) z := by
        rw [hasDerivAt_iff_isLittleO]
        refine Asymptotics.IsBigO.trans_isLittleO (g := fun w => ‖w - z‖ ^ 2) ?_ ?_
        · refine Asymptotics.IsBigO.of_bound (6 / η ^ 2 * ∑' n, ‖a n‖) ?_
          filter_upwards [Metric.ball_mem_nhds z η0] with w hw
          have near : ‖w - z‖ ≤ η := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le
          have bw : w ∈ below := by
            have := (abs_le.mp ((abs_im_le_norm (w - z)).trans near)).2
            rw [sub_im] at this
            show w.im ≤ 0
            simp only [η] at this
            linarith
          have s1 : Summable fun n => T n w := Summable.of_norm_bounded sa fun n => bT n w bw
          have s2 : Summable fun n => T n z := Summable.of_norm_bounded sa fun n => bT n z hz.le
          rw [smul_eq_mul, ← tsum_mul_left, ← s1.tsum_sub s2, ← (s1.sub s2).tsum_sub (sD.mul_left _)]
          rw [Real.norm_of_nonneg (sq_nonneg ‖w - z‖)]
          have b : ∀ n, ‖T n w - T n z - (w - z) * D n‖ ≤ ‖a n‖ * (6 / η ^ 2 * ‖w - z‖ ^ 2) := fun n => by
            have := one_level (e0 n) η0 (z := z) (w := w) (by simp only [η]; linarith) near
            rw [show T n w - T n z - (w - z) * D n = a n * (cexp (-(I * e n) * w) - cexp (-(I * e n) * z) - (w - z) * (-(I * e n) * cexp (-(I * e n) * z))) by simp only [T, D]; ring, norm_mul]
            exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
          refine (tsum_of_norm_bounded ((sa.mul_right _).hasSum) b).trans (le_of_eq ?_)
          rw [tsum_mul_right]
          ring
        · have l : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝 z) (𝓝 0) := by
            have := (continuous_id.sub (continuous_const (y := z))).norm.tendsto z
            simpa using this
          rw [Asymptotics.isLittleO_iff]
          intro c c0
          filter_upwards [l.eventually (gt_mem_nhds c0)] with w hw
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
      exact hd.differentiableAt
    exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => cexp (-(I * m) * z)) z).mul d).differentiableWithinAt
  · simp only
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [T, turn, e]
    rw [mul_left_comm, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast
    ring

/-- **Matter and light have such an energy.** Let there be states `e n` of length one, orthogonal to each other, from which all states can be added up. Let the law turn each of them with an energy `E n`, and let all these energies lie above some number. Then the energy has a lowest value in the sense used here. -/
theorem has_floor {U : ℝ → C ≃ₗᵢ[ℂ] C} {e : ℕ → C} (one : Orthonormal ℂ e) (all : ∀ x, HasSum (fun n => ⟪e n, x⟫_ℂ • e n) x) {E : ℕ → ℝ} {m : ℝ} (least : ∀ n, m ≤ E n)
    (turns : ∀ n t, U t (e n) = turn (-E n * t) • e n) : Floor fun t => U t := fun φ ψ => by
  have s : Summable fun n => ‖⟪φ, e n⟫_ℂ * ⟪e n, ψ⟫_ℂ‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ((one.inner_products_summable φ).add (one.inner_products_summable ψ))
    rw [norm_mul, norm_inner_symm]
    nlinarith [sq_nonneg (‖⟪e n, φ⟫_ℂ‖ - ‖⟪e n, ψ⟫_ℂ‖), sq_nonneg ‖⟪e n, φ⟫_ℂ‖, sq_nonneg ‖⟪e n, ψ⟫_ℂ‖]
  obtain ⟨F, c, d, h⟩ := levels s least
  refine ⟨F, c, d, fun t => ?_⟩
  rw [h]
  have hs := ((all ψ).mapL ((U t).toContinuousLinearEquiv : C →L[ℂ] C)).mapL (innerSL ℂ φ)
  have : ∀ n, (innerSL ℂ φ) (((U t).toContinuousLinearEquiv : C →L[ℂ] C) (⟪e n, ψ⟫_ℂ • e n)) = turn (-E n * t) * (⟪φ, e n⟫_ℂ * ⟪e n, ψ⟫_ℂ) := fun n => by
    have : ((U t).toContinuousLinearEquiv : C →L[ℂ] C) (⟪e n, ψ⟫_ℂ • e n) = ⟪e n, ψ⟫_ℂ • turn (-E n * t) • e n := by
      rw [map_smul]
      exact congrArg _ (turns n t)
    rw [this, innerSL_apply, inner_smul_right, inner_smul_right]
    ring
  simp only [this] at hs
  exact hs.tsum_eq

end clock

#print axioms square
#print axioms silent
#print axioms never_seen
#print axioms never_exact
#print axioms no_marks
#print axioms one_level
#print axioms levels
#print axioms has_floor
end Neverexact
