import Turns
import Offaxis

/- **The geometry of the state with both polarizations.** The metric on the axis has a closed form. Its determinant is one. The two directions in which it stretches and shrinks lengths turn with the time, by a right angle divided by two in the past and the same amount in the future. The metrics at two different instants do not commute, so no choice of directions makes this wave one with a single polarization. Products of lengths at any events are sharp in this state. -/
namespace Twisted
open Swaps Mirror Weave Entries Glide Roots Turns Firm Least Offaxis
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- The time from the instant `0`, together with a length `A`. -/
noncomputable def far (A τ : ℝ) : ℝ := √(A ^ 2 + τ ^ 2)

/-- The strength of the wave. -/
noncomputable def force (α ν : ℝ) : ℝ := √((α + 2 * ν) ^ 2 - α ^ 2)

/-- **The metric on the axis.** -/
noncomputable def shape (α ν : ℝ) (a b : Bool) (τ : ℝ) : ℝ := (match a, b with
  | false, false => (α + 2 * ν) ^ 2 + τ ^ 2 + (α + 2 * ν) * force α ν
  | true, true => (α + 2 * ν) ^ 2 + τ ^ 2 - (α + 2 * ν) * force α ν
  | false, true => τ * force α ν
  | true, false => τ * force α ν) / (far α τ * far (α + 2 * ν) τ)

variable {α ν : ℝ}

theorem force_sq (α0 : 0 < α) (ν0 : 0 < ν) : force α ν ^ 2 = (α + 2 * ν) ^ 2 - α ^ 2 := Real.sq_sqrt (by nlinarith [mul_pos α0 ν0])

theorem force_pos (α0 : 0 < α) (ν0 : 0 < ν) : 0 < force α ν := Real.sqrt_pos.mpr (by nlinarith [mul_pos α0 ν0])

theorem far_pos {A : ℝ} (A0 : 0 < A) (τ : ℝ) : 0 < far A τ := Real.sqrt_pos.mpr (by positivity)

theorem far_sq (A τ : ℝ) : far A τ ^ 2 = A ^ 2 + τ ^ 2 := Real.sq_sqrt (by positivity)

theorem far_norm (A τ : ℝ) : ‖(τ * Complex.I + A : ℂ)‖ = far A τ := by
  rw [Complex.norm_def, Complex.normSq_apply, far]
  congr 1
  simp
  ring

theorem root_real {x : ℝ} (h : 0 < x) : root (x : ℂ) = (√x : ℝ) := by
  rw [root, ← Complex.ofReal_log h.le, show (Real.log x : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log h]

/-- What the four numbers have in common. -/
noncomputable def common (α ν τ : ℝ) : ℂ := (root (τ * Complex.I + α) * root (τ * Complex.I + α + 2 * ν))⁻¹

section common
variable (α0 : 0 < α) (ν0 : 0 < ν) (τ : ℝ)
include α0

theorem near_ne : (τ * Complex.I + α : ℂ) ≠ 0 := ne_of_re (by simpa using α0)

include ν0
theorem next_ne : (τ * Complex.I + α + 2 * ν : ℂ) ≠ 0 := ne_of_re (by simp; positivity)

theorem gg_common : gg α ν τ = (τ * Complex.I + α + 2 * ν) * common α ν τ := by
  have h := root_sq (next_ne α0 ν0 τ)
  have := root_ne (τ * Complex.I + α : ℂ)
  have := root_ne (τ * Complex.I + α + 2 * ν : ℂ)
  rw [gg, common]
  calc _ = root (τ * Complex.I + α + 2 * ν : ℂ) * root (τ * Complex.I + α + 2 * ν : ℂ) * (root (τ * Complex.I + α) * root (τ * Complex.I + α + 2 * ν))⁻¹ := by field_simp
    _ = _ := by rw [h]

omit ν0 in
theorem ll_common : ll α ν τ = (τ * Complex.I + α) * common α ν τ := by
  have h := root_sq (near_ne α0 τ)
  have := root_ne (τ * Complex.I + α : ℂ)
  have := root_ne (τ * Complex.I + α + 2 * ν : ℂ)
  rw [ll, common]
  calc _ = root (τ * Complex.I + α : ℂ) * root (τ * Complex.I + α : ℂ) * (root (τ * Complex.I + α) * root (τ * Complex.I + α + 2 * ν))⁻¹ := by field_simp
    _ = _ := by rw [h]

theorem hh_common : hh α ν τ = force α ν * common α ν τ := by
  have n := next_ne α0 ν0 τ
  have b0 : 0 < α + 2 * ν := by positivity
  have e1 : ((α : ℂ) + 2 * ν + α) = ((2 * (α + ν) : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((α : ℂ) + 2 * ν + α + 2 * ν) = ((2 * (α + 2 * ν) : ℝ) : ℂ) := by push_cast; ring
  rw [hh, gg_common α0 ν0, e2, e1, root_real (by positivity), root_real (by positivity)]
  rw [show 2 * (ν : ℂ) * ((τ * Complex.I + α + 2 * ν) * common α ν τ) / (τ * Complex.I + α + 2 * ν) = 2 * ν * common α ν τ by field_simp]
  have k : 2 * ν / √(ν / (α + 2 * ν)) * (√(2 * (α + ν)) / √(2 * (α + 2 * ν))) = force α ν := by
    refine (sq_eq_sq₀ (by positivity) (force_pos α0 ν0).le).mp ?_
    rw [force_sq α0 ν0, mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [← k]
  push_cast
  ring

theorem common_sq : conj (common α ν τ) * common α ν τ = (((far α τ * far (α + 2 * ν) τ)⁻¹ : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, common, norm_inv, norm_mul, inv_pow, mul_pow, root_norm _ (near_ne α0 τ), root_norm _ (next_ne α0 ν0 τ), far_norm, show (τ * Complex.I + α + 2 * ν : ℂ) = τ * Complex.I + ((α + 2 * ν : ℝ) : ℂ) by push_cast; ring, far_norm]

/-- **The metric on the axis in closed form.** -/
theorem shaped_tones (a b : Bool) : shaped (tones α ν) a b τ = (shape α ν a b τ : ℂ) := by
  have c := common_sq α0 ν0 τ
  have f : (force α ν : ℂ) ^ 2 = (α + 2 * ν) ^ 2 - α ^ 2 := by exact_mod_cast force_sq α0 ν0
  have w : ∀ x y : ℂ, conj (x * common α ν τ) * (y * common α ν τ) = conj x * y * (((far α τ * far (α + 2 * ν) τ)⁻¹ : ℝ) : ℂ) := fun x y => by
    rw [← c, map_mul]; ring
  have t1 : tones α ν false false τ = (1 / 2 * (force α ν + (τ * Complex.I + α + 2 * ν) + (τ * Complex.I + α))) * common α ν τ := by
    rw [tones, hh_common α0 ν0, gg_common α0 ν0, ll_common α0]; ring
  have t2 : tones α ν false true τ = (Complex.I / 2 * (force α ν + (τ * Complex.I + α + 2 * ν) - (τ * Complex.I + α))) * common α ν τ := by
    rw [tones, hh_common α0 ν0, gg_common α0 ν0, ll_common α0]; ring
  have t3 : tones α ν true false τ = (Complex.I / 2 * (force α ν + (τ * Complex.I + α) - (τ * Complex.I + α + 2 * ν))) * common α ν τ := by
    rw [tones, hh_common α0 ν0, gg_common α0 ν0, ll_common α0]; ring
  have t4 : tones α ν true true τ = (1 / 2 * ((τ * Complex.I + α + 2 * ν) + (τ * Complex.I + α) - force α ν)) * common α ν τ := by
    rw [tones, hh_common α0 ν0, gg_common α0 ν0, ll_common α0]; ring
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have i2 := Complex.I_sq
  rw [shaped, Fintype.sum_bool]
  cases a <;> cases b <;> simp only [t1, t2, t3, t4, w, shape] <;> rw [← add_mul, div_eq_mul_inv _ (far α τ * far (α + 2 * ν) τ), Complex.ofReal_mul] <;> congr 1 <;>
    simp only [map_mul, map_add, map_sub, map_div₀, map_one, h2, Complex.conj_I, Complex.conj_ofReal] <;> push_cast
  · linear_combination (1 / 2 : ℂ) * f + (-(τ : ℂ) ^ 2 - (force α ν + 2 * ν) ^ 2 / 4) * i2
  · linear_combination (Complex.I / 2) * f - τ * force α ν * i2
  · linear_combination -(Complex.I / 2) * f - τ * force α ν * i2
  · linear_combination (1 / 2 : ℂ) * f + (-(τ : ℂ) ^ 2 - (force α ν - 2 * ν) ^ 2 / 4) * i2
end common

/-- The determinant is one. -/
theorem shape_det (α0 : 0 < α) (ν0 : 0 < ν) (τ : ℝ) : shape α ν false false τ * shape α ν true true τ - shape α ν false true τ * shape α ν true false τ = 1 := by
  have a := far_pos α0 τ
  have b := far_pos (A := α + 2 * ν) (by positivity) τ
  have f := force_sq α0 ν0
  have x := far_sq α τ
  have y := far_sq (α + 2 * ν) τ
  simp only [shape]
  field_simp
  rw [x, y]
  linear_combination (-(α + 2 * ν) ^ 2 - τ ^ 2) * f

/-- **The metrics at two instants do not commute.** So the directions in which the wave acts are not fixed, and the wave does not have one polarization only. -/
theorem shape_turns (α0 : 0 < α) (ν0 : 0 < ν) (τ τ' : ℝ) : ∑ d, shape α ν false d τ * shape α ν d true τ' - ∑ d, shape α ν false d τ' * shape α ν d true τ = 2 * (α + 2 * ν) * force α ν ^ 2 * (τ' - τ) / ((far α τ * far (α + 2 * ν) τ) * (far α τ' * far (α + 2 * ν) τ')) := by
  have a := far_pos α0 τ
  have b := far_pos (A := α + 2 * ν) (by positivity) τ
  have a' := far_pos α0 τ'
  have b' := far_pos (A := α + 2 * ν) (by positivity) τ'
  simp only [Fintype.sum_bool, shape]
  field_simp
  ring

theorem shape_apart (α0 : 0 < α) (ν0 : 0 < ν) {τ τ' : ℝ} (h : τ ≠ τ') : ∑ d, shape α ν false d τ * shape α ν d true τ' ≠ ∑ d, shape α ν false d τ' * shape α ν d true τ := fun e => by
  have k := shape_turns α0 ν0 τ τ'
  rw [e, sub_self] at k
  have := far_pos α0 τ
  have := far_pos (A := α + 2 * ν) (by positivity) τ
  have := far_pos α0 τ'
  have := far_pos (A := α + 2 * ν) (by positivity) τ'
  have := force_pos α0 ν0
  exact div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr h.symm)) (by positivity) k.symm

/-- **The direction of stretching turns.** At the time `(α + 2 ν) tan 2ψ` the lengths in the direction with the angle `ψ` are the ones that are stretched most. The angle goes from `-π/4` to `π/4` as the wave passes. -/
theorem shape_axes (α0 : 0 < α) (ν0 : 0 < ν) {ψ : ℝ} (h1 : -(Real.pi / 4) < ψ) (h2 : ψ < Real.pi / 4) (a : Bool) :
    let v : Bool → ℝ := fun a => if a then Real.sin ψ else Real.cos ψ
    let τ := (α + 2 * ν) * Real.tan (2 * ψ)
    ∑ b, shape α ν a b τ * v b = (far (α + 2 * ν) τ + force α ν) / far α τ * v a := by
  intro v τ
  have b0 : 0 < α + 2 * ν := by positivity
  have c0 : 0 < Real.cos (2 * ψ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have one := Real.sin_sq_add_cos_sq (2 * ψ)
  have B : far (α + 2 * ν) τ = (α + 2 * ν) / Real.cos (2 * ψ) := by
    refine (sq_eq_sq₀ (far_pos b0 τ).le (by positivity)).mp ?_
    simp only [far_sq, τ, Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination one
  have t : τ * Real.cos (2 * ψ) = (α + 2 * ν) * Real.sin (2 * ψ) := by
    simp only [τ, Real.tan_eq_sin_div_cos]
    field_simp
  have A := far_pos α0 τ
  have B' := far_pos b0 τ
  have sq := far_sq (α + 2 * ν) τ
  have e1 : (α + 2 * ν) * Real.cos ψ + τ * Real.sin ψ = far (α + 2 * ν) τ * Real.cos ψ := by
    refine mul_right_cancel₀ c0.ne' ?_
    rw [B, add_mul, mul_right_comm τ, t, mul_right_comm (_ / _), div_mul_cancel₀ _ c0.ne', Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 2 * (α + 2 * ν) * Real.cos ψ * Real.sin_sq_add_cos_sq ψ
  have e2 : τ * Real.cos ψ - (α + 2 * ν) * Real.sin ψ = far (α + 2 * ν) τ * Real.sin ψ := by
    refine mul_right_cancel₀ c0.ne' ?_
    rw [B, sub_mul, mul_right_comm τ, t, mul_right_comm (_ / _), div_mul_cancel₀ _ c0.ne', Real.cos_two_mul, Real.sin_two_mul]
    ring
  cases a <;> simp only [Fintype.sum_bool, shape, v, if_true, Bool.false_eq_true, if_false] <;> field_simp <;> rw [← sq]
  · linear_combination force α ν * e1
  · linear_combination force α ν * e2

theorem tones_continuous (α0 : 0 < α) (ν0 : 0 < ν) (a b : Bool) : Continuous (tones α ν a b) := by
  have k : Continuous (common α ν) := continuous_iff_continuousAt.mpr fun τ => by
    refine ContinuousAt.inv₀ (ContinuousAt.mul ?_ ?_) (mul_ne_zero (root_ne _) (root_ne _))
    · exact ContinuousAt.comp (g := root) (root_continuous (by simpa using α0)) (by fun_prop)
    · exact ContinuousAt.comp (g := root) (root_continuous (by simp; positivity)) (by fun_prop)
  have g : Continuous (gg α ν) := by rw [show gg α ν = _ from funext (gg_common α0 ν0)]; fun_prop
  have l : Continuous (ll α ν) := by rw [show ll α ν = _ from funext (ll_common α0)]; fun_prop
  have h : Continuous (hh α ν) := by rw [show hh α ν = _ from funext (hh_common α0 ν0)]; fun_prop
  cases a <;> cases b <;> unfold tones <;> fun_prop

/-- The largest entry. -/
theorem tones_bounded (α0 : 0 < α) (ν0 : 0 < ν) : ∃ K, ∀ a b τ, ‖tones α ν a b τ‖ ≤ K := by
  have b0 : 0 < α + 2 * ν := by positivity
  have one : ∀ {x : ℂ} {y : ℝ}, ‖x‖ ^ 2 ≤ y → ‖x‖ ≤ 1 + y := fun {x y} h => by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have c : ∀ τ, ‖common α ν τ‖ ^ 2 = (far α τ * far (α + 2 * ν) τ)⁻¹ := fun τ => by
    have := common_sq α0 ν0 τ
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    exact_mod_cast this
  have low : ∀ {A : ℝ}, 0 < A → ∀ τ, A ≤ far A τ := fun {A} hA τ => Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg τ])
  have next : ∀ τ, far (α + 2 * ν) τ ≤ (α + 2 * ν) / α * far α τ := fun τ => by
    refine (sq_le_sq₀ (far_pos b0 τ).le (by have := far_pos α0 τ; positivity)).mp ?_
    rw [mul_pow, far_sq, far_sq, div_pow]
    have : 1 ≤ (α + 2 * ν) ^ 2 / α ^ 2 := by rw [one_le_div (by positivity)]; nlinarith [mul_pos α0 ν0]
    have : (α + 2 * ν) ^ 2 / α ^ 2 * (α ^ 2 + τ ^ 2) = (α + 2 * ν) ^ 2 + (α + 2 * ν) ^ 2 / α ^ 2 * τ ^ 2 := by field_simp
    nlinarith [sq_nonneg τ]
  have below : ∀ τ, far α τ ≤ far (α + 2 * ν) τ := fun τ => Real.sqrt_le_sqrt (by nlinarith [mul_pos α0 ν0])
  have g : ∀ τ, ‖gg α ν τ‖ ≤ 1 + (α + 2 * ν) / α := fun τ => one (by
    have x := far_pos α0 τ
    have y := far_pos b0 τ
    rw [gg_common α0 ν0, norm_mul, mul_pow, c, show (τ * Complex.I + α + 2 * ν : ℂ) = τ * Complex.I + ((α + 2 * ν : ℝ) : ℂ) by push_cast; ring, far_norm]
    calc _ = far (α + 2 * ν) τ / far α τ := by field_simp
      _ ≤ _ := (div_le_iff₀ x).mpr (next τ))
  have l : ∀ τ, ‖ll α ν τ‖ ≤ 1 + 1 := fun τ => one (by
    have x := far_pos α0 τ
    have y := far_pos b0 τ
    rw [ll_common α0, norm_mul, mul_pow, c, far_norm]
    calc _ = far α τ / far (α + 2 * ν) τ := by field_simp
      _ ≤ _ := (div_le_one y).mpr (below τ))
  have h : ∀ τ, ‖hh α ν τ‖ ≤ 1 + force α ν ^ 2 * (α * (α + 2 * ν))⁻¹ := fun τ => one (by
    rw [hh_common α0 ν0, norm_mul, mul_pow, c, Complex.norm_real, Real.norm_of_nonneg (force_pos α0 ν0).le]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul (low α0 τ) (low b0 τ) b0.le (far_pos α0 τ).le)) (sq_nonneg _))
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  have hH : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  refine ⟨(1 + force α ν ^ 2 * (α * (α + 2 * ν))⁻¹) + (1 + (α + 2 * ν) / α) + (1 + 1), fun a b τ => ?_⟩
  have g := g τ
  have l := l τ
  have h := h τ
  have three : ∀ {k x y z : ℂ} {X Y Z : ℝ}, ‖k‖ = 1 / 2 → ‖x‖ ≤ X → ‖y‖ ≤ Y → ‖z‖ ≤ Z → ‖k * (x + y + z)‖ ≤ X + Y + Z := fun {k x y z X Y Z} hk hx hy hz => by
    rw [norm_mul, hk]
    have := norm_add₃_le (a := x) (b := y) (c := z)
    linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]
  cases a <;> cases b
  · exact three hH h g l
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three hI h g ((norm_neg _).trans_le l))
    simp only [tones]; ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three hI h ((norm_neg _).trans_le g) l)
    simp only [tones]; ring
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three hH ((norm_neg _).trans_le h) g l)
    simp only [tones]; ring

/-- **All products of lengths at events are sharp in the state with both polarizations.** -/
theorem twisted_events (α0 : 0 < α) (ν0 : 0 < ν) {n : ℕ} {r : ℝ} (hr : 1 / 2 < r) (x : Fin n → ℝ × ℝ) (hx : ∀ i, (x i).1 ≠ 0) {p : Fin n → ℂ → Bool → ℂ} (hp : ∀ i a, Good fun z => p i z a) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => lengths hr c p x ord (turned α ν c κ) - (∏ i, average (fun a b τ => (shape α ν a b τ : ℂ)) (p i) (x i).1 (x i).2) • into (turned α ν c (κ + 2 * r * ord.length))) =o[atTop] size (turned α ν) := by
  obtain ⟨K, bd⟩ := tones_bounded α0 ν0
  have e : shaped (tones α ν) = fun a b τ => (shape α ν a b τ : ℂ) := by
    funext a b τ
    exact shaped_tones α0 ν0 τ a b
  have := events (turned_solid α0 ν0) hr (tones_continuous α0 ν0) bd x hx hp nd full κ
  rwa [e] at this

#print axioms force_sq
#print axioms force_pos
#print axioms far_pos
#print axioms far_sq
#print axioms far_norm
#print axioms root_real
#print axioms near_ne
#print axioms next_ne
#print axioms gg_common
#print axioms ll_common
#print axioms hh_common
#print axioms common_sq
#print axioms shaped_tones
#print axioms shape_det
#print axioms shape_turns
#print axioms shape_apart
#print axioms shape_axes
#print axioms tones_continuous
#print axioms tones_bounded
#print axioms twisted_events
end Twisted
