import Drifting

/- **The two bounds for a body that hardly changes.** The mean change of the state of the body is at most `y` at all times up to `T`. `calm_energy` uses the long time `T`. The force of the light added up over this time is `Φ T - Φ 0`, and `A ^ 2` bounds its mean square. For light this sum is the potential of the field, and it stays bounded because light has no part that does not swing. Then the state nearly commutes with the energy `h`. `calm_force` uses a short time `s`. `L` bounds how fast the force changes. Then the state nearly commutes with the energy plus the force. -/
namespace Calmbody
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Standstill (acts)
open Courses Meanbound Bodycourse Drifting

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} {h : W →L[ℂ] W} {n : Ω → ℝ} {d K T y : ℝ}

/-- **Over a long time: the state nearly commutes with the energy.** -/
theorem calm_energy [SFinite μ] (C : Course μ τ R F x r E g) (law : Law R h) (self : adjoint h = h) (S : Seen μ τ F x r n d K T) (g0 : 0 ≤ g) (y0 : 0 ≤ y) (still : ∀ u, 0 ≤ u → u ≤ T → Atmost μ (gone τ x u) y)
    {Φ : ℝ → Ω → W →L[ℂ] W} (hΦ : ∀ z u, HasDerivAt (fun u => Φ u z) (F (τ u z)) u) (mΦ : StronglyMeasurable fun z => Φ T z - Φ 0 z) {A : ℝ} (A0 : 0 ≤ A) (bΦ : Atmost μ (fun z => ‖Φ T z - Φ 0 z‖ ^ 2 * ‖x z‖ ^ 2) (A ^ 2)) (T0 : 0 < T) :
    Atmost μ (fun z => ‖acts h (own (x z))‖) (rate ‖h‖ d K y g + (y + 2 * A) / T) := by
  have r0 : 0 ≤ rate ‖h‖ d K y g := rate_pos (norm_nonneg h) S.d0 S.K0 y0 g0
  have mx : Measurable fun z => ‖x z‖ := S.state.norm.measurable
  have D := drifts C law self S g0 y0 still (Ψ := fun u z => u • h + Φ u z) (Ψ' := fun u z => h + F (τ u z))
    (fun z u => (((hasDerivAt_id' u).smul_const h).add (hΦ z u)).congr_deriv (by rw [one_smul])) (N := fun _ _ => 0) (fun u z => by rw [sub_self, norm_zero]) measurable_const T0.le le_rfl (ν := 0)
    (fun u _ _ => by unfold Atmost; simp) le_rfl
  have B3 : Atmost μ (fun z => ‖Φ T z - Φ 0 z‖ * ‖x z‖ * ‖x z‖) A :=
    (cs (mΦ.norm.measurable.mul mx) mx (fun z => by positivity) (fun z => norm_nonneg _) (bΦ.mono fun z => by rw [mul_pow]) (weight C)).weaken (le_of_eq (by rw [Real.sqrt_sq A0, Real.sqrt_one, mul_one]))
  have mg : Measurable fun z => gone τ x T z := slice (gone_meas S) T
  have B23 : Atmost μ (fun z => gone τ x T z + 2 * (‖Φ T z - Φ 0 z‖ * ‖x z‖ * ‖x z‖)) (y + 2 * A) := (still T T0.le le_rfl).add (B3.const_mul zero_le_two) mg y0 (by positivity)
  have tot := B23.add D (mg.add (((mΦ.norm.measurable.mul mx).mul mx).const_mul 2)) (by positivity) (by positivity)
  have point : Atmost μ (fun z => T * ‖acts h (own (x z))‖) (y + 2 * A + T * (rate ‖h‖ d K y g + 2 * 0)) := tot.mono fun z => by
    have e : Complex.I • (T • acts h (own (x z))) = (own (x (τ T z)) - own (x z) + Complex.I • acts (T • h + Φ T z - ((0 : ℝ) • h + Φ 0 z)) (own (x z))) - (own (x (τ T z)) - own (x z)) - Complex.I • acts (Φ T z - Φ 0 z) (own (x z)) := by
      rw [show T • h + Φ T z - ((0 : ℝ) • h + Φ 0 z) = T • h + (Φ T z - Φ 0 z) by rw [zero_smul, zero_add]; abel, acts_plus, acts_real, smul_add]
      abel
    have a : ‖Complex.I • acts (Φ T z - Φ 0 z) (own (x z))‖ ≤ 2 * (‖Φ T z - Φ 0 z‖ * ‖x z‖ * ‖x z‖) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (acts_small _ _).trans ?_
      have o := mul_le_mul_of_nonneg_left (own_small (x z)) (mul_nonneg zero_le_two (norm_nonneg (Φ T z - Φ 0 z)))
      linarith
    have k := congrArg norm e
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg T0.le] at k
    rw [k]
    refine (norm_sub_le _ _).trans ?_
    have b := norm_sub_le (own (x (τ T z)) - own (x z) + Complex.I • acts (T • h + Φ T z - ((0 : ℝ) • h + Φ 0 z)) (own (x z))) (own (x (τ T z)) - own (x z))
    show _ ≤ gone τ x T z + 2 * (‖Φ T z - Φ 0 z‖ * ‖x z‖ * ‖x z‖) + ‖own (x (τ T z)) - own (x z) + Complex.I • acts (T • h + Φ T z - ((0 : ℝ) • h + Φ 0 z)) (own (x z))‖
    unfold gone
    linarith
  refine ((point.const_mul (inv_nonneg.mpr T0.le)).weaken (le_of_eq ?_)).mono fun z => by rw [inv_mul_cancel_left₀ T0.ne']
  field_simp
  ring

/-- **Over a short time: the state nearly commutes with the energy plus the force.** -/
theorem calm_force [SFinite μ] (C : Course μ τ R F x r E g) (law : Law R h) (self : adjoint h = h) (S : Seen μ τ F x r n d K T) (g0 : 0 ≤ g) (y0 : 0 ≤ y) (still : ∀ u, 0 ≤ u → u ≤ T → Atmost μ (gone τ x u) y)
    {L s : ℝ} (L0 : 0 ≤ L) (s0 : 0 < s) (sT : s ≤ T) (turns : ∀ u, 0 ≤ u → u ≤ s → Atmost μ (fun z => ‖F (τ u z) - F z‖ ^ 2 * ‖x z‖ ^ 2) ((L * u) ^ 2)) :
    Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) (rate ‖h‖ d K y g + 2 * (L * s) + y / s) := by
  have r0 : 0 ≤ rate ‖h‖ d K y g := rate_pos (norm_nonneg h) S.d0 S.K0 y0 g0
  have mx : Measurable fun z => ‖x z‖ := S.state.norm.measurable
  have mN : Measurable fun p : ℝ × Ω => ‖F (τ p.1 p.2) - F p.2‖ := ((S.forces.comp_measurable S.flow).sub (S.forces.comp_measurable measurable_snd)).norm.measurable
  have bN : ∀ u, 0 ≤ u → u ≤ s → Atmost μ (fun z => ‖F (τ u z) - F z‖ * ‖x z‖ ^ 2) (L * s) := fun u u0 us => by
    have mu : Measurable fun z => ‖F (τ u z) - F z‖ := slice mN u
    have k := cs (mu.mul mx) mx (fun z => by positivity) (fun z => norm_nonneg _) ((turns u u0 us).mono fun z => by rw [mul_pow]) (weight C)
    refine (k.weaken ?_).mono fun z => le_of_eq (by ring)
    rw [Real.sqrt_sq (mul_nonneg L0 u0), Real.sqrt_one, mul_one]
    exact mul_le_mul_of_nonneg_left us L0
  have D := drifts C law self S g0 y0 still (Ψ := fun u z => u • (h + F z)) (Ψ' := fun _ z => h + F z)
    (fun z u => ((hasDerivAt_id' u).smul_const (h + F z)).congr_deriv (by rw [one_smul])) (N := fun u z => ‖F (τ u z) - F z‖) (fun u z => by rw [add_sub_add_left_eq_sub]) mN s0.le sT (ν := L * s) bN (by positivity)
  have mg : Measurable fun z => gone τ x s z := slice (gone_meas S) s
  have tot := (still s s0.le sT).add D mg y0 (by positivity)
  have point : Atmost μ (fun z => s * ‖acts (h + F z) (own (x z))‖) (y + s * (rate ‖h‖ d K y g + 2 * (L * s))) := tot.mono fun z => by
    have e : Complex.I • (s • acts (h + F z) (own (x z))) = (own (x (τ s z)) - own (x z) + Complex.I • acts (s • (h + F z) - (0 : ℝ) • (h + F z)) (own (x z))) - (own (x (τ s z)) - own (x z)) := by
      rw [zero_smul, sub_zero, acts_real]
      abel
    have k := congrArg norm e
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg s0.le] at k
    rw [k]
    refine (norm_sub_le _ _).trans ?_
    show _ ≤ gone τ x s z + ‖own (x (τ s z)) - own (x z) + Complex.I • acts (s • (h + F z) - (0 : ℝ) • (h + F z)) (own (x z))‖
    unfold gone
    linarith
  refine ((point.const_mul (inv_nonneg.mpr s0.le)).weaken (le_of_eq ?_)).mono fun z => by rw [inv_mul_cancel_left₀ s0.ne']
  field_simp
  ring

#print axioms calm_energy
#print axioms calm_force
end Calmbody
