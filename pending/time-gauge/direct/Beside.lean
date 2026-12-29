import Sinks

/- A solution of the equation without time, next to a solution of Schrödinger's equation. Both start together at some volume, and they stay together. -/
namespace Beside
open Complex Set Sinks
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The equation without time, written for its growing part `g` and its shrinking part `f`. -/
structure Timeless (K : ℝ → E →L[ℂ] E) (κ a : ℝ) (g f : ℝ → E) : Prop where
  grow : ∀ v, a ≤ v → HasDerivAt g (-(I * κ) • (g v + (1 / 2 : ℂ) • K v (g v + f v))) v
  shrink : ∀ v, a ≤ v → HasDerivAt f ((I * κ) • (f v + (1 / 2 : ℂ) • K v (g v + f v))) v

/-- Schrödinger's equation, with the volume in the place of time. The first term is the same for all states, and `K` is the energy of all waves and what they do to each other. -/
def Lives (K : ℝ → E →L[ℂ] E) (κ a : ℝ) (ψ : ℝ → E) : Prop :=
  ∀ v, a ≤ v → HasDerivAt ψ (-(I * κ) • (ψ v + (1 / 2 : ℂ) • K v (ψ v))) v

/-- The two parts together are the same as the equation `x'' = -κ² (1 + K) x`, in which nothing is a time. -/
theorem from_equation {K : ℝ → E →L[ℂ] E} {κ a : ℝ} {x y : ℝ → E} (hx : ∀ v, a ≤ v → HasDerivAt x ((κ : ℂ) • y v) v)
    (hy : ∀ v, a ≤ v → HasDerivAt y (-(κ : ℂ) • (x v + K v (x v))) v) : Timeless K κ a (fun v => x v + I • y v) (fun v => x v - I • y v) := by
  have k : ∀ v, (x v + I • y v) + (x v - I • y v) = (2 : ℂ) • x v := fun v => by module
  refine ⟨fun v hv => ((hx v hv).add ((hy v hv).const_smul I)).congr_deriv ?_, fun v hv => ((hx v hv).sub ((hy v hv).const_smul I)).congr_deriv ?_⟩
  all_goals
    rw [k, map_smul]
    have i : I * I = -1 := I_mul_I
    match_scalars <;> first | ring1 | linear_combination (-(κ : ℂ)) * i | linear_combination (κ : ℂ) * i

theorem to_equation {K : ℝ → E →L[ℂ] E} {κ a : ℝ} {g f : ℝ → E} (h : Timeless K κ a g f) :
    (∀ v, a ≤ v → HasDerivAt (fun v => (1 / 2 : ℂ) • (g v + f v)) ((κ : ℂ) • ((-(I / 2)) • (g v - f v))) v) ∧
      ∀ v, a ≤ v → HasDerivAt (fun v => (-(I / 2)) • (g v - f v)) (-(κ : ℂ) • ((1 / 2 : ℂ) • (g v + f v) + K v ((1 / 2 : ℂ) • (g v + f v)))) v := by
  refine ⟨fun v hv => (((h.grow v hv).add (h.shrink v hv)).const_smul (1 / 2 : ℂ)).congr_deriv ?_, fun v hv => (((h.grow v hv).sub (h.shrink v hv)).const_smul (-(I / 2))).congr_deriv ?_⟩
  · module
  · rw [map_smul]
    have i : I * I = -1 := I_mul_I
    match_scalars <;> linear_combination ((κ : ℂ) / 2) * i

theorem flip {P : E →L[ℂ] E} (sym : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) (x y : E) : ⟪y, P x⟫_ℂ = (starRingEnd ℂ) ⟪x, P y⟫_ℂ := by
  rw [← sym, inner_conj_symm]

variable {K K' : ℝ → E →L[ℂ] E} {q M m a κ : ℝ} {g f ψ : ℝ → E}

/-- The size of a solution of Schrödinger's equation does not change. -/
theorem steady (h : Holds K K' q M m a) (hψ : Lives K κ a ψ) {v w : ℝ} (hv : a ≤ v) (hw : a ≤ w) : ‖ψ v‖ = ‖ψ w‖ := by
  have key : ∀ v, a ≤ v → ‖ψ v‖ ^ 2 = ‖ψ a‖ ^ 2 := fun v hv => by
    refine constant_of_has_deriv_right_zero (f := fun t => ‖ψ t‖ ^ 2) (a := a) (b := v) (fun t ht => (sized (hψ t ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => ((sized (hψ t ht.1)).congr_deriv ?_).hasDerivWithinAt) v (right_mem_Icc.mpr hv)
    have r : (⟪ψ t, K t (ψ t)⟫_ℂ).im = 0 := conj_eq_iff_im.mp (flip (h.sym t ht.1) _ _).symm
    have r' : (⟪ψ t, ψ t⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
    simp [inner_smul_right, inner_add_right, r, r']
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ((key v hv).trans (key w hw).symm)

/-- The rate of the whole energy of a solution of the equation without time, counted with both parts. -/
theorem whole_rate (h : Holds K K' q M m a) (t : Timeless K κ a g f) {v : ℝ} (hv : a ≤ v) :
    HasDerivAt (fun v => ‖g v‖ ^ 2 + ‖f v‖ ^ 2 + 1 / 2 * (⟪g v + f v, K v (g v + f v)⟫_ℂ).re) (1 / 2 * (⟪g v + f v, K' v (g v + f v)⟫_ℂ).re) v := by
  refine (((sized (t.grow v hv)).add (sized (t.shrink v hv))).add ((heated (h.der v hv) (h.sym v hv) ((t.grow v hv).add (t.shrink v hv))).const_mul _)).congr_deriv ?_
  have e1 : (⟪g v, g v⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
  have e2 : (⟪f v, f v⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
  have e3 : -(I * (κ : ℂ)) • (g v + (1 / 2 : ℂ) • K v (g v + f v)) + (I * (κ : ℂ)) • (f v + (1 / 2 : ℂ) • K v (g v + f v)) = -(I * (κ : ℂ)) • (g v - f v) := by module
  rw [e3]
  simp only [inner_smul_right, inner_smul_left, inner_add_right, inner_sub_left, neg_mul, neg_re, map_neg, map_mul, conj_I, conj_ofReal, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, sub_re, sub_im, e1, e2]
  norm_num
  ring

omit [InnerProductSpace ℂ E] in
theorem twice (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- The size of a solution is at most its whole energy, up to the part below zero. -/
theorem size_le (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) (x y : E) : (1 - dip q m a v) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 + 1 / 2 * (⟪x + y, K v (x + y)⟫_ℂ).re := by
  have l : -dip q m a v * ‖x + y‖ ^ 2 ≤ (⟪x + y, K v (x + y)⟫_ℂ).re := h.low v hv (x + y)
  have := mul_le_mul_of_nonneg_left (twice x y) (dip_nonneg h hv)
  linarith

/-- The whole energy of a solution, corrected for the part below zero, never rises. -/
theorem sinks (h : Holds K K' q M m a) (t : Timeless K κ a g f) :
    AntitoneOn (fun v => (‖g v‖ ^ 2 + ‖f v‖ ^ 2 + 1 / 2 * (⟪g v + f v, K v (g v + f v)⟫_ℂ).re) / (1 - dip q m a v)) (Ici a) := by
  have pos : ∀ v, a ≤ v → 0 < 1 - dip q m a v := fun v hv => by linarith [dip_le h hv, h.half]
  have d : ∀ v ∈ Ici a, HasDerivAt _ _ v := fun v hv => (whole_rate h t hv).div ((dip_rate h hv).const_sub 1) (pos v hv).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun v hv => (d v hv).continuousAt.continuousWithinAt) (fun v hv => (d v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
  have hv' : a ≤ v := interior_subset hv
  have e := (d v hv').deriv
  refine e.trans_le (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
  have r := rises_little h hv' (g v + f v)
  have w := size_le h hv' (g v) (f v)
  have p : 0 ≤ q / v * dip q m a v := mul_nonneg (div_nonneg (by linarith [h.q0]) (h.a0.le.trans hv')) (dip_nonneg h hv')
  have p1 := pos v hv'
  have k1 := mul_le_mul_of_nonneg_left (twice (g v) (f v)) p
  have k2 := mul_le_mul_of_nonneg_left w p
  have k3 := mul_le_mul_of_nonneg_right (r.trans k1) p1.le
  nlinarith

/-- The distance to Schrödinger's equation, with a part of the energy added, rises only by the square of the energy. -/
theorem apart_rate (h : Holds K K' q M m a) (t : Timeless K κ a g f) (hψ : Lives K κ a ψ) {v : ℝ} (hv : a ≤ v) :
    HasDerivAt (fun v => ‖g v - ψ v‖ ^ 2 + 1 / 4 * (⟪g v - ψ v + f v, K v (g v - ψ v + f v)⟫_ℂ).re)
      (1 / 4 * (⟪g v - ψ v + f v, K' v (g v - ψ v + f v)⟫_ℂ).re + κ / 4 * (⟪K v (ψ v), K v (g v + f v)⟫_ℂ).im) v := by
  have dD := (t.grow v hv).sub (hψ v hv)
  refine ((sized dD).add ((heated (h.der v hv) (h.sym v hv) (dD.add (t.shrink v hv))).const_mul _)).congr_deriv ?_
  set d := g v - ψ v with hd
  have hg : g v = d + ψ v := by rw [hd]; abel
  have e0 : -(I * (κ : ℂ)) • (g v + (1 / 2 : ℂ) • K v (g v + f v)) - -(I * (κ : ℂ)) • (ψ v + (1 / 2 : ℂ) • K v (ψ v)) = -(I * (κ : ℂ)) • (d + (1 / 2 : ℂ) • K v (d + f v)) := by
    rw [hg]; simp only [map_add]; module
  have e1 : -(I * (κ : ℂ)) • (d + (1 / 2 : ℂ) • K v (d + f v)) + (I * (κ : ℂ)) • (f v + (1 / 2 : ℂ) • K v (g v + f v)) = -(I * (κ : ℂ)) • (d - f v - (1 / 2 : ℂ) • K v (ψ v)) := by
    rw [hg]; simp only [map_add]; module
  rw [e0, e1]
  simp only [Pi.sub_apply, Pi.add_apply, ← hd]
  rw [hg]
  have s := h.sym v hv
  have r1 : (⟪d, d⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
  have r2 : (⟪d, K v d⟫_ℂ).im = 0 := conj_eq_iff_im.mp (flip s _ _).symm
  have r3 : (⟪f v, K v (f v)⟫_ℂ).im = 0 := conj_eq_iff_im.mp (flip s _ _).symm
  have r4 : (⟪f v, K v d⟫_ℂ).im = -(⟪d, K v (f v)⟫_ℂ).im := by rw [flip s d (f v), conj_im]
  have r5 : (⟪K v (ψ v), K v (ψ v)⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
  have r6 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [map_add, r6, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, inner_sub_left, neg_mul, neg_re, map_neg, map_mul, conj_I, conj_ofReal, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, sub_re, sub_im, r1, r2, r3, r4, r5]
  ring

end Beside

#print axioms Beside.from_equation
#print axioms Beside.to_equation
#print axioms Beside.steady
#print axioms Beside.sinks
#print axioms Beside.apart_rate
