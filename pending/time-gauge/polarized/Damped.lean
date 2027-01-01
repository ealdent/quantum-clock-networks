import Weighing

/- **The energy and the angle.** The energy of the waves is what drives their time. The factor `e ^ (-E)` is the part of the full angle that they leave far away. The file shows how the two belong together for every state: if the energy acts on a state nearly like the number `y`, the factor acts nearly like `e ^ (-y)`. -/
namespace Damped
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Regained Clocks Proper Smallest Weighing
open Filter Topology
open scoped InnerProductSpace ComplexConjugate

theorem damp_time {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (x : Space) : damp r hr (time t x) = time t (damp r hr x) := by
  refine into_dense.induction_on (p := fun x => damp r hr (time t x) = time t (damp r hr x)) x (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
  show damp r hr (time t (into q)) = time t (damp r hr (into q))
  rw [time_into, damp_into, damp_into, time_into]
  refine congrArg into ?_
  change move _ (move _ q) = move _ (move _ q)
  rw [move_add, move_add]
  congr 2
  exact Subtype.ext (add_comm _ _)

/-- The energy of a damped state is the damped energy. -/
theorem energy_damp {r : ℝ} (hr : 0 ≤ r) (q : Waves) : energy (slide (ahead r hr) q) = damp r hr (energy q) := by
  have a := moves (slide (ahead r hr) q)
  have b := ((damp r hr).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (moves q)
  have c : HasDerivAt (fun t => time t (into (slide (ahead r hr) q))) (damp r hr (-Complex.I • energy q)) 0 := by
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show time t (into (slide (ahead r hr) q)) = damp r hr (time t (into q))
    rw [damp_time, damp_into]
  have e := a.unique c
  rw [map_smul] at e
  exact smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) e

/-- **To damp a state is to let the energy act.** -/
theorem damps_by (p q : Waves) : ∃ G : ℝ → ℂ, (∀ r (hr : 0 ≤ r), G r = ⟪into p, damp r hr (into q)⟫_ℂ) ∧ ∀ r (hr : 0 ≤ r), HasDerivAt G (-⟪into p, damp r hr (energy q)⟫_ℂ) r := by
  obtain ⟨δ, dp, F, dF, hF⟩ := smooth (back p) q
  refine ⟨fun r => F (δ + r), fun r hr => ?_, fun r hr => ?_⟩
  · rw [damp_into, into.inner_map_map]
    exact (hF (ahead r hr)).symm
  have hd : (δ : ℂ) + r ∈ right := by show 0 < ((δ : ℂ) + r).re; rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; linarith
  have d : HasDerivAt F (deriv F (δ + r)) (δ + r) := ((dF _ hd).differentiableAt (right_open.mem_nhds hd)).hasDerivAt
  have a : HasDerivAt (fun t : ℝ => ⟪into p, time t (into (slide (ahead r hr) q))⟫_ℂ) ⟪into p, -Complex.I • energy (slide (ahead r hr) q)⟫_ℂ 0 := by
    have := (hasDerivAt_const (0 : ℝ) (into p)).inner ℂ (moves (slide (ahead r hr) q))
    simpa using this
  have b : HasDerivAt (fun t : ℝ => ⟪into p, time t (into (slide (ahead r hr) q))⟫_ℂ) (deriv F (δ + r) * Complex.I) 0 := by
    have line : HasDerivAt (fun t : ℝ => ((δ : ℂ) + r) + t * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add ((δ : ℂ) + r)
    have d' : HasDerivAt F (deriv F (δ + r)) (((δ : ℂ) + r) + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using d
    refine (d'.comp (0 : ℝ) line).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show ⟪into p, time t (into (slide (ahead r hr) q))⟫_ℂ = F (((δ : ℂ) + r) + t * Complex.I)
    rw [time_into, into.inner_map_map]
    have h := hF ⟨(ahead r hr).1 + (Glide.later t).1, by rw [Complex.add_re]; exact add_nonneg (ahead r hr).2 (Glide.later t).2⟩
    have m : ⟪p, pass t (slide (ahead r hr) q)⟫_ℂ = product (back p) (move (Glide.later t) (move (ahead r hr) q)) := rfl
    rw [m, move_add]
    refine h.trans (congrArg F ?_)
    show (δ : ℂ) + (r + t * Complex.I) = _
    ring
  have e : -⟪into p, damp r hr (energy q)⟫_ℂ = deriv F (δ + r) := by
    have := a.unique b
    rw [inner_smul_right, energy_damp] at this
    linear_combination -Complex.I * this - (⟪into p, damp r hr (energy q)⟫_ℂ + deriv F (δ + r)) * Complex.I_mul_I
  rw [e]
  have line : HasDerivAt (fun r : ℝ => (δ : ℂ) + r) 1 r := by simpa using (hasDerivAt_id r).ofReal_comp.const_add (δ : ℂ)
  simpa using d.comp r line

/-- **If the energy is nearly a number, so is the factor for the angle.** The state may be any state on which the energy acts. -/
theorem valued {Φ w : Space} (h : HasDerivAt (fun t => time t Φ) (-Complex.I • w) 0) (y : ℝ) : ‖(Real.exp y : ℂ) • fall Φ - Φ‖ ≤ max 1 (Real.exp y) * ‖w - (y : ℂ) • Φ‖ := by
  set C := max 1 (Real.exp y)
  have C0 : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  set χ := w - (y : ℂ) • Φ
  -- the energy of a state with finitely many waves against this state
  have move : ∀ q : Waves, ⟪energy q, Φ⟫_ℂ = ⟪into q, w⟫_ℂ := fun q => by
    have a : HasDerivAt (fun t : ℝ => ⟪into q, time t Φ⟫_ℂ) ⟪into q, -Complex.I • w⟫_ℂ 0 := by simpa using (hasDerivAt_const (0 : ℝ) (into q)).inner ℂ h
    have n : HasDerivAt (fun t : ℝ => time (-t) (into q)) (Complex.I • energy q) 0 := by
      have m : HasDerivAt (fun t => time t (into q)) (-Complex.I • energy q) (-(0 : ℝ)) := by rw [neg_zero]; exact moves q
      refine (HasDerivAt.scomp (0 : ℝ) m (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
      rw [neg_smul, neg_smul, one_smul, neg_neg]
    have b : HasDerivAt (fun t : ℝ => ⟪time (-t) (into q), Φ⟫_ℂ) ⟪Complex.I • energy q, Φ⟫_ℂ 0 := by simpa using n.inner ℂ (hasDerivAt_const (0 : ℝ) Φ)
    have s : (fun t : ℝ => ⟪time (-t) (into q), Φ⟫_ℂ) = fun t : ℝ => ⟪into q, time t Φ⟫_ℂ := funext fun t => by
      rw [← (time t).inner_map_map (time (-t) (into q)), ← time_add, add_neg_cancel, time_zero]
    rw [s] at b
    have e := b.unique a
    rw [inner_smul_left, inner_smul_right, Complex.conj_I] at e
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) e
  have one : ∀ q : Waves, ‖⟪(Real.exp y : ℂ) • fall Φ - Φ, into q⟫_ℂ‖ ≤ C * ‖χ‖ * ‖into q‖ := fun q => by
    let ζ := (y : ℂ) • into q - energy q
    have test : ∀ r (hr : 0 ≤ r), ‖⟪Φ, damp r hr ζ⟫_ℂ‖ ≤ ‖χ‖ * ‖into q‖ := fun r hr => by
      have e : ⟪damp r hr ζ, Φ⟫_ℂ = -⟪damp r hr (into q), χ⟫_ℂ := by
        rw [map_sub, map_smul, ← energy_damp, inner_sub_left, inner_smul_left, Complex.conj_ofReal, move, damp_into, inner_sub_right, inner_smul_right]
        ring
      rw [← inner_conj_symm, e, RCLike.norm_conj, norm_neg, mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (Deficit.damp_short hr _) (norm_nonneg _))
    have near : ‖⟪Φ, (Real.exp y : ℂ) • fall (into q) - into q⟫_ℂ‖ ≤ C * (‖χ‖ * ‖into q‖ + ‖Φ - Φ‖ * ‖ζ‖) := by
      refine into_dense.induction_on (p := fun x => ‖⟪x, (Real.exp y : ℂ) • fall (into q) - into q⟫_ℂ‖ ≤ C * (‖χ‖ * ‖into q‖ + ‖x - Φ‖ * ‖ζ‖)) Φ (isClosed_le (by fun_prop) (by fun_prop)) fun p => ?_
      obtain ⟨G, hG, dG⟩ := damps_by p q
      let g : ℝ → ℂ := fun r => (Real.exp (r * y) : ℂ) * G r
      have dg : ∀ r (hr : 0 ≤ r), HasDerivAt g ((Real.exp (r * y) : ℂ) * ⟪into p, damp r hr ζ⟫_ℂ) r := fun r hr => by
        have a : HasDerivAt (fun r : ℝ => Real.exp (r * y)) (Real.exp (r * y) * y) r := by simpa using ((hasDerivAt_id r).mul_const y).exp
        refine (a.ofReal_comp.mul (dG r hr)).congr_deriv ?_
        rw [hG r hr, map_sub, map_smul, inner_sub_right, inner_smul_right]
        push_cast
        ring
      have bound : ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖(Real.exp (r * y) : ℂ) * (if hr : 0 ≤ r then ⟪into p, damp r hr ζ⟫_ℂ else 0)‖ ≤ C * (‖χ‖ * ‖into q‖ + ‖into p - Φ‖ * ‖ζ‖) := fun r hr => by
        rw [dif_pos hr.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) C0
        · rcases le_total 0 y with h0 | h0
          · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h0 hr.2.le)).trans (le_max_right _ _)
          · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1 h0)).trans (le_max_left _ _)
        · have s : ⟪into p, damp r hr.1 ζ⟫_ℂ = ⟪Φ, damp r hr.1 ζ⟫_ℂ + ⟪into p - Φ, damp r hr.1 ζ⟫_ℂ := by rw [inner_sub_left]; ring
          rw [s]
          exact (norm_add_le _ _).trans (add_le_add (test r hr.1) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Deficit.damp_short hr.1 _) (norm_nonneg _))))
      have m := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) (f' := fun r => (Real.exp (r * y) : ℂ) * (if hr : 0 ≤ r then ⟪into p, damp r hr ζ⟫_ℂ else 0)) (fun r hr => by simp only [dif_pos hr.1]; exact (dg r hr.1).hasDerivWithinAt) bound
      have z : damp 0 le_rfl (into q) = into q := by rw [damp_into]; exact congrArg into (move_zero q)
      have e : g 1 - g 0 = ⟪into p, (Real.exp y : ℂ) • fall (into q) - into q⟫_ℂ := by
        show (Real.exp (1 * y) : ℂ) * G 1 - (Real.exp (0 * y) : ℂ) * G 0 = _
        rw [hG 1 zero_le_one, hG 0 le_rfl, z, one_mul, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, inner_sub_right, inner_smul_right]
        rfl
      rw [e] at m
      exact m
    rw [sub_self, norm_zero, zero_mul, add_zero, ← mul_assoc] at near
    have s : ⟪(Real.exp y : ℂ) • fall Φ - Φ, into q⟫_ℂ = ⟪Φ, (Real.exp y : ℂ) • fall (into q) - into q⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      congr 2
      exact damp_inner _ _ _
    rwa [s]
  have all : ∀ x : Space, ‖⟪(Real.exp y : ℂ) • fall Φ - Φ, x⟫_ℂ‖ ≤ C * ‖χ‖ * ‖x‖ := fun x =>
    into_dense.induction_on (p := fun x => ‖⟪(Real.exp y : ℂ) • fall Φ - Φ, x⟫_ℂ‖ ≤ C * ‖χ‖ * ‖x‖) x (isClosed_le (by fun_prop) (by fun_prop)) one
  have f := all ((Real.exp y : ℂ) • fall Φ - Φ)
  rw [square, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at f
  rcases eq_or_lt_of_le (norm_nonneg ((Real.exp y : ℂ) • fall Φ - Φ)) with z | z
  · rw [← z]; exact mul_nonneg C0 (norm_nonneg _)
  · exact le_of_mul_le_mul_right f z

/-- The same for the waves together with clocks. -/
theorem valued_whole {L : Type*} [Fintype L] {Φ χ : World L} {y : ℝ} (h : ∀ l, HasDerivAt (fun t => time t (Φ l)) (-Complex.I • ((y : ℂ) • Φ l + χ l)) 0) (one : ‖Φ‖ = 1) (small : ‖χ‖ ≤ 1 / 2) : ‖many (fun _ => fall) Φ - (Real.exp (-y) : ℂ) • Φ‖ ≤ 2 * ‖χ‖ := by
  set C := max 1 (Real.exp y)
  have C0 : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  set D := many (L := L) fun _ => fall
  have a : ‖(Real.exp y : ℂ) • D Φ - Φ‖ ≤ C * ‖χ‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have v := valued (h l) y
    rw [add_sub_cancel_left] at v
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) v 2
  have short : ‖D Φ‖ ≤ 1 := by
    rw [← one, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (Deficit.damp_short zero_le_one _) 2
  have e : D Φ - (Real.exp (-y) : ℂ) • Φ = (Real.exp (-y) : ℂ) • ((Real.exp y : ℂ) • D Φ - Φ) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases le_total 0 y with h0 | h0
  · rw [show C = Real.exp y from max_eq_right (Real.one_le_exp h0), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  · have C1 : C = 1 := max_eq_left (Real.exp_le_one_iff.mpr h0)
    rw [C1, one_mul] at a
    have t := norm_sub_norm_le Φ ((Real.exp y : ℂ) • D Φ)
    rw [norm_sub_rev, one, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at t
    have s := mul_le_mul_of_nonneg_left short (Real.exp_pos y).le
    have half : 1 / 2 ≤ Real.exp y := by linarith
    rw [C1, mul_one, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith

#print axioms damp_time
#print axioms energy_damp
#print axioms damps_by
#print axioms valued
#print axioms valued_whole
end Damped
