import Sinks
import Budget

/- One time with the root of the energy. The equation without time is `x'' = -κ² ω² x`, where `ω²` is one plus the energy of everything in the universe, so `ω` is the momentum of the volume itself.
   Then nothing has to be small. It is enough that all changes of `ω` add up to something finite. The energies of the parts then need not add up in Schrödinger's equation. -/
namespace Root
open Complex Set Sinks
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `m v` bounds the rate of `ω` at the volume `v`, and `M` adds these rates up. The sum over all volumes is finite. -/
structure Pace (ω ω' : ℝ → E →L[ℂ] E) (m M : ℝ → ℝ) (c a top : ℝ) : Prop where
  c0 : 0 < c
  sym : ∀ v, a ≤ v → ∀ x y, ⟪ω v x, y⟫_ℂ = ⟪x, ω v y⟫_ℂ
  low : ∀ v, a ≤ v → ∀ x, c * ‖x‖ ≤ ‖ω v x‖
  der : ∀ v, a ≤ v → HasDerivAt ω (ω' v) v
  pull : ∀ v, a ≤ v → ‖ω' v‖ ≤ m v
  sum : ∀ v, a ≤ v → HasDerivAt M (m v) v
  all : ∀ v, a ≤ v → M v ≤ top

/-- The equation without time. -/
structure Timeless (ω : ℝ → E →L[ℂ] E) (κ a : ℝ) (x y : ℝ → E) : Prop where
  first : ∀ v, a ≤ v → HasDerivAt x ((κ : ℂ) • y v) v
  second : ∀ v, a ≤ v → HasDerivAt y (-(κ : ℂ) • ω v (ω v (x v))) v

/-- Schrödinger's equation. The energy operator is `ω`. -/
def Lives (ω : ℝ → E →L[ℂ] E) (κ a : ℝ) (ψ : ℝ → E) : Prop := ∀ v, a ≤ v → HasDerivAt ψ (-(I * κ) • ω v (ψ v)) v

variable {ω ω' : ℝ → E →L[ℂ] E} {m M : ℝ → ℝ} {c a top κ : ℝ} {x y ψ : ℝ → E}

theorem grow (h : Pace ω ω' m M c a top) (t : Timeless ω κ a x y) {v : ℝ} (hv : a ≤ v) :
    HasDerivAt (fun v => ω v (x v) + I • y v) (-(I * κ) • ω v (ω v (x v) + I • y v) + ω' v (x v)) v := by
  refine ((applied (h.der v hv) (t.first v hv)).add ((t.second v hv).const_smul I)).congr_deriv ?_
  have i : I * I = -1 := I_mul_I
  simp only [map_add, map_smul]
  match_scalars <;> first | ring1 | linear_combination (κ : ℂ) * i

noncomputable def size (ω : ℝ → E →L[ℂ] E) (x y : ℝ → E) (v : ℝ) : ℝ := ‖ω v (x v)‖ ^ 2 + ‖y v‖ ^ 2

theorem size_rate (h : Pace ω ω' m M c a top) (t : Timeless ω κ a x y) {v : ℝ} (hv : a ≤ v) : HasDerivAt (size ω x y) (2 * (⟪ω v (x v), ω' v (x v)⟫_ℂ).re) v := by
  refine ((sized (applied (h.der v hv) (t.first v hv))).add (sized (t.second v hv))).congr_deriv ?_
  have e : (⟪y v, ω v (ω v (x v))⟫_ℂ).re = (⟪ω v (x v), ω v (y v)⟫_ℂ).re := by rw [← h.sym v hv, ← inner_conj_symm, conj_re]
  simp only [inner_add_right, map_smul, inner_smul_right, add_re, re_ofReal_mul, neg_mul, neg_re, e]
  ring

theorem small (h : Pace ω ω' m M c a top) {v : ℝ} (hv : a ≤ v) (u : E) : ‖u‖ ≤ ‖ω v u‖ / c := by rw [le_div_iff₀ h.c0, mul_comm]; exact h.low v hv u

theorem m0 (h : Pace ω ω' m M c a top) {v : ℝ} (hv : a ≤ v) : 0 ≤ m v := (norm_nonneg _).trans (h.pull v hv)

/-- What is there at one volume bounds what is there at all later ones. -/
theorem bounded (h : Pace ω ω' m M c a top) (t : Timeless ω κ a x y) {S v : ℝ} (hS : a ≤ S) (hv : S ≤ v) : size ω x y v ≤ size ω x y S * Real.exp (2 / c * (top - M S)) := by
  have c0 := h.c0
  have d : ∀ u ∈ Ici S, HasDerivAt (fun u => size ω x y u * Real.exp (-(2 / c) * M u)) _ u := fun u hu => (size_rate h t (hS.trans hu)).mul (((h.sum u (hS.trans hu)).const_mul (-(2 / c))).exp)
  have anti : AntitoneOn (fun u => size ω x y u * Real.exp (-(2 / c) * M u)) (Ici S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici S) (fun u hu => (d u hu).continuousAt.continuousWithinAt) (fun u hu => (d u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu := interior_subset hu
    have au := hS.trans hu
    rw [(d u hu).deriv]
    have k1 : (⟪ω u (x u), ω' u (x u)⟫_ℂ).re ≤ m u / c * size ω x y u := by
      calc _ ≤ ‖ω u (x u)‖ * ‖ω' u (x u)‖ := (re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖ω u (x u)‖ * (m u * (‖ω u (x u)‖ / c)) := by
          gcongr; exact ((ω' u).le_opNorm _).trans (mul_le_mul (h.pull u au) (small h au _) (norm_nonneg _) (m0 h au))
        _ = m u / c * ‖ω u (x u)‖ ^ 2 := by ring
        _ ≤ _ := by have := m0 h au; unfold size; gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
    have := mul_le_mul_of_nonneg_right k1 (Real.exp_pos (-(2 / c) * M u)).le
    calc _ = 2 * ((⟪ω u (x u), ω' u (x u)⟫_ℂ).re * Real.exp (-(2 / c) * M u)) - 2 * (m u / c * size ω x y u * Real.exp (-(2 / c) * M u)) := by ring
      _ ≤ 0 := by linarith
  have k := anti left_mem_Ici hv hv
  have s0 : 0 ≤ size ω x y S := by unfold size; positivity
  simp only at k
  have e : Real.exp (-(2 / c) * M S) * Real.exp (2 / c * M v) = Real.exp (2 / c * (M v - M S)) := by rw [← Real.exp_add]; congr 1; ring
  have e' : Real.exp (-(2 / c) * M v) * Real.exp (2 / c * M v) = 1 := by rw [← Real.exp_add]; simp
  calc size ω x y v = size ω x y v * Real.exp (-(2 / c) * M v) * Real.exp (2 / c * M v) := by rw [mul_assoc, e', mul_one]
    _ ≤ size ω x y S * Real.exp (-(2 / c) * M S) * Real.exp (2 / c * M v) := by gcongr
    _ = size ω x y S * Real.exp (2 / c * (M v - M S)) := by rw [mul_assoc, e]
    _ ≤ _ := by have := h.all v (hS.trans hv); gcongr

/-- **One time whenever the changes add up to something finite.** If a solution of the equation without time and a solution of Schrödinger's equation agree at the volume `S`, their distance at every later
    volume is at most a fixed number times the sum of all changes of `ω` after `S`. The number of dimensions does not matter, and the energies may stay large for ever. -/
theorem stay (h : Pace ω ω' m M c a top) (t : Timeless ω κ a x y) (l : Lives ω κ a ψ) {S v : ℝ} (hS : a ≤ S) (hv : S ≤ v) (e : ψ S = ω S (x S) + I • y S) :
    ‖ω v (x v) + I • y v - ψ v‖ ≤ Real.sqrt (size ω x y S * Real.exp (2 / c * (top - M S))) / c * (top - M S) := by
  have c0 := h.c0
  set B := Real.sqrt (size ω x y S * Real.exp (2 / c * (top - M S))) / c with hB
  have B0 : 0 ≤ B := by positivity
  have dD : ∀ u, a ≤ u → HasDerivAt (fun u => ω u (x u) + I • y u - ψ u) (-(I * κ) • ω u (ω u (x u) + I • y u - ψ u) + ω' u (x u)) u := fun u hu =>
    ((grow h t hu).sub (l u hu)).congr_deriv (by simp only [map_sub]; module)
  have bx : ∀ u, S ≤ u → ‖x u‖ ≤ B := fun u hu => by
    refine (small h (hS.trans hu) _).trans ?_
    rw [hB]; gcongr
    refine Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg ‖y u‖)).trans (bounded h t hS hu))
  have k := Budget.climb (Φ := fun u => ‖ω u (x u) + I • y u - ψ u‖ ^ 2) (Φ' := fun u => 2 * (⟪ω u (x u) + I • y u - ψ u, -(I * κ) • ω u (ω u (x u) + I • y u - ψ u) + ω' u (x u)⟫_ℂ).re)
    (v := fun u => B * M u) (f := fun u => B * m u) (c := -(B * M S)) (J := 0) hv (fun u hu => (sized (dD u (hS.trans hu.1))).hasDerivWithinAt) (fun u hu => ((h.sum u (hS.trans hu.1)).const_mul B).hasDerivWithinAt)
    (fun u hu => mul_nonneg B0 (m0 h (hS.trans hu.1))) le_rfl (fun u hu => ?_) (fun u hu => ?_) (by simp [e])
  · have up : M v ≤ top := h.all v (hS.trans hv)
    have mono : M S ≤ M v := by
      have := monotoneOn_of_deriv_nonneg (convex_Ici S) (f := M) (fun u hu => (h.sum u (hS.trans hu)).continuousAt.continuousWithinAt) (fun u hu => (h.sum u (hS.trans (interior_subset hu))).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(h.sum u (hS.trans (interior_subset hu))).deriv]; exact m0 h (hS.trans (interior_subset hu)))
      exact this left_mem_Ici hv hv
    have k' : ‖ω v (x v) + I • y v - ψ v‖ ^ 2 ≤ (B * (M v - M S)) ^ 2 := by convert k using 1 <;> ring
    refine ((abs_le_of_sq_le_sq' k' (mul_nonneg B0 (by linarith))).2).trans ?_
    gcongr
  · have au := hS.trans hu.1
    simp only
    rw [Real.sqrt_sq (norm_nonneg _)]
    have r : (⟪ω u (x u) + I • y u - ψ u, ω u (ω u (x u) + I • y u - ψ u)⟫_ℂ).im = 0 := conj_eq_iff_im.mp (by rw [inner_conj_symm, h.sym u au])
    have z : (⟪ω u (x u) + I • y u - ψ u, -(I * κ) • ω u (ω u (x u) + I • y u - ψ u)⟫_ℂ).re = 0 := by rw [inner_smul_right, mul_re, r]; simp
    rw [inner_add_right, add_re, z, zero_add]
    have : (⟪ω u (x u) + I • y u - ψ u, ω' u (x u)⟫_ℂ).re ≤ ‖ω u (x u) + I • y u - ψ u‖ * (m u * B) :=
      (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (((ω' u).le_opNorm _).trans (mul_le_mul (h.pull u au) (bx u hu.1) (norm_nonneg _) (m0 h au))) (norm_nonneg _)))
    linarith
  · have : M S ≤ M u := by
      have := monotoneOn_of_deriv_nonneg (convex_Ici S) (f := M) (fun u hu => (h.sum u (hS.trans hu)).continuousAt.continuousWithinAt) (fun u hu => (h.sum u (hS.trans (interior_subset hu))).differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [(h.sum u (hS.trans (interior_subset hu))).deriv]; exact m0 h (hS.trans (interior_subset hu)))
      exact this left_mem_Ici hu.1 hu.1
    have := mul_le_mul_of_nonneg_left this B0
    linarith

/-- The waves that broke the sum of the energies in four and more dimensions do no harm here. The energy may fall with any power, however small. -/
theorem any_power {q C : ℝ} (q0 : 0 < q) (C0 : 0 ≤ C) (a0 : 0 < a) :
    let r : ℝ → ℝ := fun v => Real.sqrt (1 + C * v ^ (-q))
    let r' : ℝ → ℝ := fun v => C * (-q / v * v ^ (-q)) / (2 * Real.sqrt (1 + C * v ^ (-q)))
    Pace (E := E) (fun v => ((r v : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E) (fun v => ((r' v : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E) (fun v => C * (q / v * v ^ (-q)) / 2) (fun v => -(C / 2) * v ^ (-q)) 1 a 0 := by
  intro r r'
  have p : ∀ v, a ≤ v → 0 < v ^ (-q) := fun v hv => Real.rpow_pos_of_pos (a0.trans_le hv) _
  have r1 : ∀ v, a ≤ v → 1 ≤ r v := fun v hv => Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg C0 (p v hv).le))
  refine ⟨one_pos, fun v _ x y => ?_, fun v hv x => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, conj_ofReal]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_real, Real.norm_of_nonneg (zero_le_one.trans (r1 v hv))]
    exact mul_le_mul_of_nonneg_right (r1 v hv) (norm_nonneg _)
  · have d := (((power (p := -q) (a0.trans_le hv)).const_mul C).const_add 1).sqrt (by have := mul_nonneg C0 (p v hv).le; positivity)
    exact (d.ofReal_comp).smul_const (ContinuousLinearMap.id ℂ E)
  · have v0 := a0.trans_le hv
    have pv := p v hv
    rw [norm_smul, norm_real]
    refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    have e : r' v = -(C * (q / v * v ^ (-q)) / (2 * r v)) := by simp only [r', r]; ring
    have := r1 v hv
    rw [e, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr; linarith
  · exact ((power (p := -q) (a0.trans_le hv)).const_mul (-(C / 2))).congr_deriv (by ring)
  · have := mul_nonneg C0 (p v hv).le
    linarith

#print axioms grow
#print axioms bounded
#print axioms stay
#print axioms any_power
end Root
