import Sizedial
import Exactmarks

/- **One life of a closed universe, told by its size.** `Closed` is the equation of general relativity for a closed universe that has the same size `a` everywhere. It is filled with radiation of the constant `R` and with matter that has finitely many levels. No time is in this equation. In units of conformal time it says that the energy of gravity, `- (p ^ 2 + a ^ 2) / 2`, the constant `R` of the radiation and the energy `h + μ a d` of the matter add up to zero. For a field with the mass `μ`, `h` is the energy of its waves, and the mass acts on them in proportion to the size `a`. So the coupling of the matter to the clock is the one that gravity gives.

`every_story`: in every such state the marks of the size (`Sizedial.moment`) show one solution of Schrödinger's equation in the universe with the size `largest R * cos η`. `cosmic` writes this equation in the time of a clock on the wall, where the size is `√(A ^ 2 - τ ^ 2)`. -/
namespace Sizelife
open ContinuousLinearMap Nearnumber Wavedial Sizedial
open OneTime (turn turn_norm turn_add)
open Bodycourse Onedipole Mustturn
open scoped ComplexConjugate

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The momentum `p` that belongs to the size, applied to a state that is written in the levels `n`. -/
noncomputable def push (g : ℕ → W) (n : ℕ) : W := (Complex.I * (((√2)⁻¹ : ℝ) : ℂ)) • ((√(n : ℝ) : ℂ) • g (n - 1) - (√((n : ℝ) + 1) : ℂ) • g (n + 1))

/-- **The equation without time for a closed universe.** `R` is the constant of the radiation and `μ` is the mass of the field. Size and momentum are in the units of Planck. -/
structure Closed (R μ : ℝ) (h d : W →L[ℂ] W) (φ : ℕ → W) : Prop where
  one : HasSum (fun n => ‖φ n‖ ^ 2) 1
  zero : ∀ n, -((1 / 2 : ℂ) • (push (push φ) n + size (size φ) n)) + (R : ℂ) • φ n + h (φ n) + (μ : ℂ) • d (size φ n) = 0

theorem roots (x : ℕ) : (√(x : ℝ) : ℂ) * √(x : ℝ) = x ∧ (√((x : ℝ) + 1) : ℂ) * √((x : ℝ) + 1) = x + 1 := by
  constructor
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg x), Complex.ofReal_natCast]
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl

theorem half : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  norm_num

theorem mix (x y z : W) {c i α β u v : ℂ} (cc : c * c = 1 / 2) (ii : i * i = -1) : (1 / 2 : ℂ) • ((i * c) • (α • (i * c) • (u • x - α • y) - β • (i * c) • (β • y - v • z)) + c • (α • c • (u • x + α • y) + β • c • (β • y + v • z))) = ((α * α + β * β) / 2) • y := by
  match_scalars
  · linear_combination c ^ 2 * α * u / 2 * ii
  · linear_combination -(c ^ 2 * (α ^ 2 + β ^ 2) / 2) * ii + (α ^ 2 + β ^ 2) * cc
  · linear_combination c ^ 2 * β * v / 2 * ii

/-- The energy of an oscillator has the levels `n + 1 / 2`. -/
theorem levels (g : ℕ → W) (n : ℕ) : (1 / 2 : ℂ) • (push (push g) n + size (size g) n) = ((n : ℂ) + 1 / 2) • g n := by
  rcases n with _ | n
  · have k := mix 0 (g 0) (g 2) (α := 0) (β := 1) (u := 0) (v := (√(((1 : ℕ) : ℝ) + 1) : ℂ)) half Complex.I_mul_I
    simp only [push, size]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, zero_add, zero_sub, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul, mul_zero, mul_one] at k ⊢
    exact k
  · have k := mix (g (n - 1)) (g (n + 1)) (g (n + 3)) (α := (√((n : ℝ) + 1) : ℂ)) (β := (√((n : ℝ) + 1 + 1) : ℂ)) (u := (√(n : ℝ) : ℂ)) (v := (√((n : ℝ) + 1 + 1 + 1) : ℂ)) half Complex.I_mul_I
    have r := (roots n).2
    have r' := (roots (n + 1)).2
    push_cast at r'
    rw [r, r'] at k
    simp only [push, size, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℂ) + 1 + 1 / 2 = ((n : ℂ) + 1 + ((n : ℂ) + 1 + 1)) / 2 by ring]
    exact k

/-- The same equation, level by level. It has the form of `Nearnumber.Still`, in which the size is the clock. The energy of the matter has the opposite sign, because the energy of the size is negative. -/
theorem closed_still [CompleteSpace W] {R μ : ℝ} {h d : W →L[ℂ] W} (sym : adjoint d = d) {φ : ℕ → W} : Closed R μ h d φ ↔ Still 1 (-h) (((μ * (√2)⁻¹ : ℝ) : ℂ) • (-d)) (R - 1 / 2) φ := by
  have back : adjoint (((μ * (√2)⁻¹ : ℝ) : ℂ) • (-d)) = ((μ * (√2)⁻¹ : ℝ) : ℂ) • (-d) := by
    rw [LinearIsometryEquiv.map_smulₛₗ, map_neg, sym, Complex.conj_ofReal]
  have e : ∀ n, (-((1 / 2 : ℂ) • (push (push φ) n + size (size φ) n)) + (R : ℂ) • φ n + h (φ n) + (μ : ℂ) • d (size φ n) = 0) ↔ (((R - 1 / 2 - 1 * n : ℝ) : ℂ) • φ n - (-h) (φ n) = (√(n : ℝ) : ℂ) • (((μ * (√2)⁻¹ : ℝ) : ℂ) • (-d)) (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint (((μ * (√2)⁻¹ : ℝ) : ℂ) • (-d)) (φ (n + 1))) := fun n => by
    rw [levels, back, ← sub_eq_zero (b := _ + _)]
    refine iff_of_eq (congrArg (· = 0) ?_)
    simp only [size, map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply]
    push_cast
    module
  exact ⟨fun c => ⟨c.one, fun n => (e n).mp (c.zero n)⟩, fun s => ⟨s.one, fun n => (e n).mpr (s.rule n)⟩⟩

/-- The largest size of the universe with the constant `R`. -/
noncomputable def largest (R : ℝ) : ℝ := √(2 * (R - 1 / 2))

/-- **Schrödinger's equation in a closed universe** that has the size `A cos η` at the conformal time `η`. This is the size of a closed universe with radiation in general relativity. It begins at `η = - π / 2` and ends at `η = π / 2`. -/
def Grows (h d : W →L[ℂ] W) (μ A : ℝ) (ψ : ℝ → W) : Prop := ∀ η, HasDerivAt ψ (-Complex.I • (h (ψ η) + ((μ * (A * Real.cos η) : ℝ) : ℂ) • d (ψ η))) η

theorem arcsin_moves {x : ℝ} (e : -1 < x) (l : x < 1) : HasDerivAt Real.arcsin (√(1 - x ^ 2))⁻¹ x := by
  rw [← Real.cos_arcsin]
  refine HasDerivAt.of_local_left_inverse Real.continuous_arcsin.continuousAt (Real.hasDerivAt_sin _) ?_ ?_
  · rw [Real.cos_arcsin]
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
  · filter_upwards [Ioo_mem_nhds e l] with y hy using Real.sin_arcsin hy.1.le hy.2.le

/-- **The same in the time of a clock on the wall.** At the time `τ`, counted from the largest size, the universe has the size `√(A ^ 2 - τ ^ 2)`. The energy of the matter is `h` divided by the size, as for waves that are stretched with space, plus `μ d`, the energy of the mass, which does not depend on the size. -/
theorem cosmic {h d : W →L[ℂ] W} {μ A : ℝ} (A0 : 0 < A) {ψ : ℝ → W} (grows : Grows h d μ A ψ) {τ : ℝ} (early : -A < τ) (late : τ < A) :
    HasDerivAt (fun τ => ψ (Real.arcsin (τ / A))) (-Complex.I • ((((√(A ^ 2 - τ ^ 2))⁻¹ : ℝ) : ℂ) • h (ψ (Real.arcsin (τ / A))) + (μ : ℂ) • d (ψ (Real.arcsin (τ / A))))) τ := by
  have l : τ / A < 1 := (div_lt_one A0).mpr late
  have e : -1 < τ / A := by rw [lt_div_iff₀ A0]; linarith
  have inner := (arcsin_moves e l).comp τ ((hasDerivAt_id τ).div_const A)
  have k := (grows (Real.arcsin (τ / A))).scomp τ inner
  have pos : 0 < 1 - (τ / A) ^ 2 := by nlinarith
  have s0 : 0 < √(1 - (τ / A) ^ 2) := Real.sqrt_pos.mpr pos
  have s : √(A ^ 2 - τ ^ 2) = A * √(1 - (τ / A) ^ 2) := by
    rw [show A ^ 2 - τ ^ 2 = A ^ 2 * (1 - (τ / A) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq A0.le]
  refine k.congr_deriv ?_
  rw [Real.cos_arcsin, s]
  set r := √(1 - (τ / A) ^ 2) with hr
  set v := ψ (Real.arcsin (τ / A))
  have rr : r * r⁻¹ = 1 := mul_inv_cancel₀ s0.ne'
  have aa : A * A⁻¹ = 1 := mul_inv_cancel₀ A0.ne'
  rw [← Complex.coe_smul]
  simp only [one_div, mul_inv]
  have rr' : (r : ℂ) * (r : ℂ)⁻¹ = 1 := by exact_mod_cast rr
  have aa' : (A : ℂ) * (A : ℂ)⁻¹ = 1 := by exact_mod_cast aa
  push_cast
  match_scalars
  · ring
  · linear_combination -Complex.I * μ * (A * (A : ℂ)⁻¹) * rr' - Complex.I * μ * aa'

/-- **The story of the matter, told by the size of the universe.** The state is `φ`, and `2 J` marks of the size are asked for. The mark `b` stands for the conformal time `b π / J`, counted from the largest size.
* `fits`: the marks are exclusive answers (`Sizedial.apart`).
* `others`: the chance to find none of the marks is at most `δ`.
* `even`: every mark has the chance `1 / (2 J)`, up to the share `δ`.
* `one`: there is one solution `ψ` of Schrödinger's equation in the universe with the largest size `largest R`. The matter that is left if the size shows the mark `b`, times `√(2 J)` and up to the turning of its phase, is `ψ` at the time `b π / J`, with an error of at most `δ`. -/
structure Story (h d : W →L[ℂ] W) (R μ : ℝ) (φ : ℕ → W) (J : ℕ) (δ : ℝ) : Prop where
  fits : J ≤ ⌊R - 1 / 2⌋₊
  others : 1 - δ ≤ ∑ n ∈ block (R - 1 / 2) J, ‖φ n‖ ^ 2
  even : ∀ b : ℤ, |b| ≤ J → |2 * J * ‖seen (R - 1 / 2) J φ b‖ ^ 2 - 1| ≤ δ
  one : ∃ ψ : ℝ → W, Grows h d μ (largest R) ψ ∧ ∀ b : ℤ, |b| ≤ J → ‖turn ((R - 1 / 2) * (b * (Real.pi / J))) • (√(2 * J) : ℂ) • seen (R - 1 / 2) J φ b - ψ (b * (Real.pi / J))‖ ≤ δ

theorem left_round {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (φ : ℕ → W) (b : ℕ) : left N J φ (b + 2 * J) = left N J φ b :=
  Finset.sum_congr rfl fun n _ => by rw [round J0]

/-- Every mark of the size is one of the marks of `Wavedial` from `0` to `2 J - 1`. -/
theorem seen_some {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (φ : ℕ → W) {b : ℤ} (hb : |b| ≤ J) : ∃ k < 2 * J, seen N J φ b = left N J φ k := by
  have := abs_le.mp hb
  by_cases pos : 0 < b
  · exact ⟨(2 * J - b).toNat, by omega, seen_left J0 N φ (by omega)⟩
  · refine ⟨(-b).toNat, by omega, ?_⟩
    rw [← left_round J0]
    exact seen_left J0 N φ (by push_cast; omega)

/-- If the marks of the size tell a solution for the turned energies, they tell a story of the matter in the universe. -/
theorem story {h d : W →L[ℂ] W} {R μ δ : ℝ} {φ : ℕ → W} {J : ℕ} (J0 : J ≠ 0) (δ0 : 0 ≤ δ) (t : Exactmarks.Tells 1 (-h) (-d) (μ * (√2)⁻¹) (R - 1 / 2) φ J δ) : Story h d R μ φ J (2 * δ) := by
  obtain ⟨fits, others, even, ψ, sol, close⟩ := t
  simp only [div_one, mul_one] at fits others even sol close
  have j : (0 : ℝ) < J := by positivity
  set N := R - 1 / 2 with hN
  refine ⟨fits, by linarith, fun b hb => ?_, fun η => turn (N * (2 * Real.pi)) • ψ (2 * Real.pi - η), fun η => ?_, fun b hb => ?_⟩
  · obtain ⟨k, hk, e⟩ := seen_some J0 N φ hb
    rw [e]
    linarith [even k hk]
  · have k := ((sol (2 * Real.pi - η)).scomp η ((hasDerivAt_id η).const_sub (2 * Real.pi))).const_smul (turn (N * (2 * Real.pi)))
    refine k.congr_deriv ?_
    have two : (√2)⁻¹ * 2 = √2 := by
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity), Real.mul_self_sqrt zero_le_two]
    have s : 2 * (μ * (√2)⁻¹ * √N) * Real.cos (1 * (2 * Real.pi - η)) = μ * (largest R * Real.cos η) := by
      rw [one_mul, Real.cos_two_pi_sub, largest, ← hN, Real.sqrt_mul zero_le_two]
      linear_combination μ * √N * Real.cos η * two
    rw [s]
    simp only [map_smul, ContinuousLinearMap.neg_apply]
    module
  · have := abs_le.mp hb
    have same : (((2 * J - b).toNat : ℕ) : ℤ) + b = 2 * J := by omega
    have c := close (2 * J - b).toNat
    rw [← seen_left J0 N φ same] at c
    have v : (((2 * J - b).toNat : ℕ) : ℝ) = 2 * J - b := by
      have : ((((2 * J - b).toNat : ℕ) : ℤ) : ℝ) + b = 2 * J := by exact_mod_cast same
      push_cast at this
      linarith
    rw [v] at c
    have at_time : (2 * J - b : ℝ) * (Real.pi / J) = 2 * Real.pi - b * (Real.pi / J) := by field_simp
    rw [at_time] at c
    have b1 : -(J : ℝ) ≤ b := by exact_mod_cast this.1
    have small : δ * ((2 * J - b) / (2 * J)) ≤ 2 * δ := by
      rw [mul_comm 2 δ]
      refine mul_le_mul_of_nonneg_left ?_ δ0
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine le_trans (le_of_eq ?_) (c.trans small)
    have back : turn (N * (b * (Real.pi / J))) = turn (N * (2 * Real.pi)) * turn (-N * (2 * Real.pi - b * (Real.pi / J))) := by
      rw [← turn_add]
      congr 1
      ring
    rw [back, mul_smul, ← smul_sub, norm_smul, turn_norm, one_mul]

/-- How strong the matter may be tied to the size. -/
theorem tied {d : W →L[ℂ] W} {R μ G : ℝ} (hG : |μ| * ‖d‖ * √(R + 1 / 2) ≤ G) : ‖((μ * (√2)⁻¹ : ℝ) : ℂ) • (-d)‖ * √((R - 1 / 2) / 1 + 1) ≤ G := by
  have r : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)
  have r0 : 0 ≤ (√2)⁻¹ := by positivity
  rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg r0, div_one, show R - 1 / 2 + 1 = R + 1 / 2 by ring]
  refine le_trans ?_ hG
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg d)) (Real.sqrt_nonneg _)
  exact mul_le_of_le_one_right (abs_nonneg μ) r

variable [CompleteSpace W]

/-- **The size tells one story of the matter in every solution of the equation without time.** The matter has an energy `h` that is bounded by `D`, and its mass acts by any quantity `d`. `G` bounds the strength of the mass at the largest size. Then there is a constant `Q` for all solutions: with the constant `R` of the radiation, which is about half the square of the largest size in units of Planck, and with `2 J` marks the error is at most `Q * (1 / (R - 1 / 2) + 1 / J ^ 2)`. -/
theorem every_story {D G : ℝ} (D0 : 0 ≤ D) (G0 : 0 ≤ G) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (h d : W →L[ℂ] W) (R μ : ℝ) (φ : ℕ → W) (J : ℕ), adjoint h = h → adjoint d = d → ‖h‖ ≤ D → |μ| * ‖d‖ * √(R + 1 / 2) ≤ G → Closed R μ h d φ → 2 ≤ J → (J : ℝ) ≤ R - 1 / 2 →
    Story h d R μ φ J (Q * (1 / (R - 1 / 2) + 1 / (J : ℝ) ^ 2)) := by
  obtain ⟨Q, Q0, tell⟩ := Exactmarks.every_solution (W := W) one_pos D0 G0
  refine ⟨2 * Q, by positivity, fun h d R μ φ J self sym hD hG s J2 le => ?_⟩
  have j : (0 : ℝ) < J := by positivity
  have N0 : 0 < R - 1 / 2 := j.trans_le le
  have k := tell (-h) (-d) (μ * (√2)⁻¹) (R - 1 / 2) φ J (by rw [map_neg, self]) (by rw [map_neg, sym]) (by rwa [norm_neg]) (tied hG) ((closed_still sym).mp s) J2 (by rwa [div_one])
  rw [div_one] at k
  rw [mul_assoc]
  exact story (by omega) (by positivity) k

#print axioms roots
#print axioms half
#print axioms mix
#print axioms levels
#print axioms closed_still
#print axioms arcsin_moves
#print axioms cosmic
#print axioms left_round
#print axioms seen_some
#print axioms story
#print axioms tied
#print axioms every_story
end Sizelife
