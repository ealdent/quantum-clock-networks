import Timeinside
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/- **A body at rest inside of a black hole shows the proper time of relativity.**

A body at rest in the tube has an inner energy `H`, with any levels. It can be an atom or a clock. In the pace in which the sphere shrinks evenly its energy is `H / a`. Light that moves along the tube has the energy `K / a ^ 2` (`load`, `within`). So the theorem of `Timeinside` holds for both.

For the body alone more can be said. Let `y n t` be what the body does by itself in the time `t`, by Schrödinger's equation with `H`. Then there are states without time in which the size `b` of the sphere and the size `c` leave the body in the state `y n τ`, where `τ` is the proper time that relativity gives for a body at rest in the black hole with the mass `(b + c) / 2`, from the size `r` of the sphere to the size `b` (`shows_proper_time`, `known`). The mean square of the error is at most `C / κ ^ 2`. The size of the sphere may go down to zero.

The proper time enters only through the energy `H / a`, which relativity gives. What the theorem adds is that the state without time follows the story of this energy.

What this does not show. That the energy of a body at rest is `H / a` in this pace is taken from relativity. The body is spread evenly along the tube. `H` is bounded. The limits of `Timeinside` hold here too. -/
namespace Bodyinside
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Timeinside Topology

/-- One over the scale `a` along the tube, for the sizes `b = r - s` and `c = a ^ 2 * b`. -/
noncomputable def pace (r s c : ℝ) : ℝ := √(r - s) / √c

/-- **The pace is the pace of the proper time in the known black hole.** On the path with `c = n + s` the mass is given by `2 m = r + n`, and relativity has `a ^ 2 = 2 m / b - 1`. In the pace in which the sphere shrinks evenly the proper time goes on by `1 / a`. -/
theorem known {r s n m : ℝ} (b0 : 0 < r - s) (hm : 2 * m = r + n) : pace r s (n + s) = 1 / √(2 * m / (r - s) - 1) := by
  have e : 2 * m / (r - s) - 1 = (n + s) / (r - s) := by
    rw [hm]
    field_simp
    ring
  rw [e, Real.sqrt_div' _ b0.le, one_div_div, pace]

/-- **The proper time** of a body at rest in the tube since the sphere had the size `r`, in the black hole with `2 m = r + n`. -/
noncomputable def proper (r n s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, pace r x (n + x)

theorem root_slope {c : ℝ} (c0 : 0 < c) : HasDerivAt (fun c => (√c)⁻¹) (-(2 * c * √c)⁻¹) c := by
  have s0 : 0 < √c := Real.sqrt_pos.mpr c0
  have e : √c ^ 2 = c := Real.sq_sqrt c0.le
  refine ((Real.hasDerivAt_sqrt c0.ne').inv s0.ne').congr_deriv ?_
  rw [e]
  field_simp

theorem root_slope₂ {c : ℝ} (c0 : 0 < c) : HasDerivAt (fun c => -(2 * c * √c)⁻¹) (3 * (4 * c ^ 2 * √c)⁻¹) c := by
  have s0 : 0 < √c := Real.sqrt_pos.mpr c0
  have e : √c ^ 2 = c := Real.sq_sqrt c0.le
  have d : HasDerivAt (fun c => 2 * c * √c) (2 * √c + 2 * c * (1 / (2 * √c))) c := by
    refine (((hasDerivAt_id c).const_mul 2).mul (Real.hasDerivAt_sqrt c0.ne')).congr_deriv ?_
    simp only [id, mul_one]
  refine (d.inv (by positivity)).neg.congr_deriv ?_
  field_simp
  nlinarith [e]

theorem slope_one {c : ℝ} (c0 : 0 < c) : HasDerivAt (fun c : ℝ => c⁻¹) (-(c ^ 2)⁻¹) c := hasDerivAt_inv c0.ne'

theorem slope_two {c : ℝ} (c0 : 0 < c) : HasDerivAt (fun c : ℝ => -(c ^ 2)⁻¹) (2 * (c ^ 3)⁻¹) c := by
  refine ((hasDerivAt_pow 2 c).inv (by positivity)).neg.congr_deriv ?_
  field_simp
  norm_num
  ring

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A body at rest and light that moves along the tube.** The body has the inner energy `H`, and light along the tube has the energy `K / a`. In the pace in which the sphere shrinks evenly this gives `H / a + K / a ^ 2`. `H` and `K` may act on the same states. -/
noncomputable def load (r : ℝ) (H K : W →L[ℂ] W) (s c : ℝ) : W →L[ℂ] W := (√(r - s) * (√c)⁻¹) • H + ((r - s) * c⁻¹) • K

theorem within (r : ℝ) {H K : W →L[ℂ] W} (hH : adjoint H = H) (hK : adjoint K = K) :
    Within (load r H K) (fun s c => (√(r - s) * -(2 * c * √c)⁻¹) • H + ((r - s) * -(c ^ 2)⁻¹) • K) (fun s c => (√(r - s) * (3 * (4 * c ^ 2 * √c)⁻¹)) • H + ((r - s) * (2 * (c ^ 3)⁻¹)) • K) := by
  have real : ∀ (x : ℝ) (A : W →L[ℂ] W), adjoint A = A → adjoint (x • A) = x • A := fun x A h => by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, h]
  have pos : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), (0 : ℝ) < p.2 := fun p hp => hp.2
  have sc : ContinuousOn (fun p : ℝ × ℝ => √p.2) (univ ×ˢ Ioi (0 : ℝ)) := by fun_prop
  refine ⟨?_, ?_, ?_, fun s c c0 => ?_, fun s c c0 => ?_, fun s c _ => ?_⟩
  · refine ((ContinuousOn.mul (by fun_prop) (sc.inv₀ fun p hp => (Real.sqrt_pos.mpr (pos p hp)).ne')).smul continuousOn_const).add
      ((ContinuousOn.mul (by fun_prop) (continuousOn_snd.inv₀ fun p hp => (pos p hp).ne')).smul continuousOn_const)
  · refine ((ContinuousOn.mul (by fun_prop) (ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun p hp => ?_))).smul continuousOn_const).add
      ((ContinuousOn.mul (by fun_prop) (ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun p hp => ?_))).smul continuousOn_const)
    · have := pos p hp
      have := Real.sqrt_pos.mpr this
      positivity
    · have := pos p hp
      positivity
  · refine ((ContinuousOn.mul (by fun_prop) (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun p hp => ?_))).smul continuousOn_const).add
      ((ContinuousOn.mul (by fun_prop) (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun p hp => ?_))).smul continuousOn_const)
    · have := pos p hp
      have := Real.sqrt_pos.mpr this
      positivity
    · have := pos p hp
      positivity
  · exact (((root_slope c0).const_mul _).smul_const H).add (((slope_one c0).const_mul _).smul_const K)
  · exact (((root_slope₂ c0).const_mul _).smul_const H).add (((slope_two c0).const_mul _).smul_const K)
  · show adjoint (_ • H + _ • K) = _
    rw [map_add, real _ H hH, real _ K hK]
    rfl

theorem proper_moves {r n s : ℝ} (n0 : 0 < n) (s0 : 0 ≤ s) : HasDerivAt (proper r n) (pace r s (n + s)) s := by
  have co : ∀ x, 0 ≤ x → ContinuousAt (fun x => pace r x (n + x)) x := fun x hx => by
    have p : 0 < n + x := by linarith
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (Real.sqrt_pos.mpr p).ne'
  have me : Measurable fun x => pace r x (n + x) := by unfold pace; fun_prop
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable fun x hx => ?_) me.stronglyMeasurable.stronglyMeasurableAtFilter (co s s0)
  rw [uIcc_of_le s0] at hx
  exact (co x hx.1).continuousWithinAt

/-- Two curves that follow the same Schrödinger equation from the same start are the same. -/
theorem together {A : ℝ → W →L[ℂ] W} {y z : ℝ → W} {T : ℝ} (self : ∀ s ∈ Icc 0 T, adjoint (A s) = A s) (hy : ∀ s ∈ Icc 0 T, HasDerivAt y (-(Complex.I • A s (y s))) s) (hz : ∀ s ∈ Icc 0 T, HasDerivAt z (-(Complex.I • A s (z s))) s)
    (e : y 0 = z 0) : ∀ s ∈ Icc 0 T, y s = z s := by
  have d : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => ‖y s - z s‖ ^ 2) 0 s := fun s hs => by
    have k : HasDerivAt (fun s => y s - z s) (-(Complex.I • A s (y s - z s))) s := ((hy s hs).sub (hz s hs)).congr_deriv (by rw [map_sub, smul_sub]; abel)
    refine (slope_square k).congr_deriv ?_
    have im : (⟪y s - z s, A s (y s - z s)⟫_ℂ).im = 0 := by
      refine Complex.conj_eq_iff_im.mp ?_
      rw [inner_conj_symm, ← adjoint_inner_right, self s hs]
    rw [inner_neg_right, inner_smul_right, Complex.neg_re, Complex.mul_re, im, Complex.I_re]
    ring
  have c := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt) fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  intro s hs
  have := c s hs
  rw [e, sub_self, norm_zero, zero_pow two_ne_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

/-- **A body at rest inside of a black hole shows the proper time of relativity.** `y n` is what the body does by itself, from the start `ξ n`. In the states `Ψ` without time the sizes of space leave it in `y n (proper r n s)`, up to an error that falls like one over `κ`. -/
theorem shows_proper_time {H : W →L[ℂ] W} (hH : adjoint H = H) {r T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁)
    {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c)
    {y : ℝ → ℝ → W} (y0 : ∀ n, y n 0 = ξ n) (life : ∀ n t, HasDerivAt (y n) (-(Complex.I • H (y n t))) t) :
    ∃ φ : ℝ → ℝ → W, (∀ n, c₀ ≤ n → ∀ s, 0 ≤ s → φ s (n + s) = y n (proper r n s)) ∧
      ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∃ Ψ G : ℝ → ℝ → W, Timeless κ (fun s c => pace r s c • H) T c₀ c₁ Ψ G ∧
        (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + s))) • Ψ s c - φ s c‖ ^ 2) ≤ C / κ ^ 2 ∧
        ∀ t ∈ Ioc 0 T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + t))) • ((Complex.I * κ)⁻¹ • G t c) - φ t c‖ ^ 2 ≤ C / κ ^ 2 := by
  have same : load r H 0 = fun s c => pace r s c • H := by
    funext s c
    refine ContinuousLinearMap.ext fun x => ?_
    show (√(r - s) * (√c)⁻¹) • H x + ((r - s) * c⁻¹) • (0 : W) = (√(r - s) / √c) • H x
    rw [smul_zero, add_zero, div_eq_mul_inv]
  have w := within r hH (K := 0) (map_zero _)
  obtain ⟨φ, -, start, law, -, rest⟩ := w.time T0 c0 c01 ξc dξ dξ₁
  rw [same] at law rest
  refine ⟨φ, fun n hn s hs => ?_, rest⟩
  have n0 := c0.trans_le hn
  refine together (A := fun s => pace r s (n + s) • H) (y := fun s => φ s (n + s)) (z := fun s => y n (proper r n s)) (T := s) (fun x _ => ?_) (fun x hx => law n x (by linarith [hx.1])) (fun x hx => ?_) ?_ s (right_mem_Icc.mpr hs)
  · show adjoint (pace r x (n + x) • H) = pace r x (n + x) • H
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hH]
  · refine (HasDerivAt.scomp (g₁ := y n) x (life n _) (proper_moves n0 hx.1)).congr_deriv ?_
    show pace r x (n + x) • -(Complex.I • H (y n (proper r n x))) = -(Complex.I • (pace r x (n + x) • H (y n (proper r n x))))
    rw [smul_neg, smul_comm]
  · show φ 0 (n + 0) = y n (proper r n 0)
    rw [add_zero, start, proper, intervalIntegral.integral_same, y0]

#print axioms known
#print axioms root_slope
#print axioms root_slope₂
#print axioms slope_one
#print axioms slope_two
#print axioms within
#print axioms proper_moves
#print axioms together
#print axioms shows_proper_time
end Bodyinside
