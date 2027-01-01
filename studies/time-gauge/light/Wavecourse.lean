import Wavedial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- **Schrödinger's equation on the dial of a wave.** `view N J φ θ` is the state of the matter at the angle `θ` of the dial of `Wavedial`. Let `φ` solve the equation without time for matter and one wave of true light. **Then `view` obeys Schrödinger's equation with the force of a classical wave, and with a rest that is at most a constant times `1 / N + 1 / J ^ 2`, at every angle** (`view_moves`, `rest_small`). Here `N` is the number of quanta and `2 J` the number of marks. -/
namespace Wavecourse
open ContinuousLinearMap Nearnumber Wavedial
open OneTime (turn turn_norm turn_add)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The force of a classical wave** with the strength of `N` quanta, at the angle `θ`. -/
noncomputable def force (N : ℝ) (A : W →L[ℂ] W) (θ : ℝ) : W →L[ℂ] W := (√N : ℂ) • (turn θ • A + turn (-θ) • adjoint A)

/-- What the interaction does to the state `φ`, seen at the angle `θ`. -/
noncomputable def pushed (N : ℝ) (J : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (θ : ℝ) : W := ∑ n ∈ block N J, turn (n * θ) • ((√(n : ℝ) : ℂ) • A (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1)))

/-- **The rest**: what the interaction does beyond the force of the classical wave. -/
noncomputable def rest (N : ℝ) (J : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (θ : ℝ) : W := pushed N J A φ θ - force N A θ (view N J φ θ)

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem slide (g : ℕ → W) {a b : ℕ} (le : a ≤ b) : ∑ n ∈ Finset.Ico a b, g n = ∑ n ∈ Finset.Ico a b, g (n + 1) + g a - g b := by
  induction b, le using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    rw [Finset.sum_Ico_succ_top le, Finset.sum_Ico_succ_top le, ih]
    abel

/-- The rest is made of two sums with the small differences of the roots, and of what happens at the two ends of the block. -/
theorem rest_eq (N : ℝ) (J : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (θ : ℝ) : rest N J A φ θ =
    turn θ • ∑ n ∈ block N J, turn (n * θ) • ((√((n : ℝ) + 1) - √N : ℝ) : ℂ) • A (φ n) + turn (-θ) • ∑ n ∈ block N J, turn (n * θ) • ((√(n : ℝ) - √N : ℝ) : ℂ) • adjoint A (φ n)
    + (turn ((⌊N⌋₊ - J : ℕ) * θ) • (√((⌊N⌋₊ - J : ℕ) : ℝ) : ℂ) • A (φ (⌊N⌋₊ - J - 1)) - turn ((⌊N⌋₊ + J : ℕ) * θ) • (√((⌊N⌋₊ + J : ℕ) : ℝ) : ℂ) • A (φ (⌊N⌋₊ + J - 1)))
    + (turn ((⌊N⌋₊ + J : ℕ) * θ - θ) • (√((⌊N⌋₊ + J : ℕ) : ℝ) : ℂ) • adjoint A (φ (⌊N⌋₊ + J)) - turn ((⌊N⌋₊ - J : ℕ) * θ - θ) • (√((⌊N⌋₊ - J : ℕ) : ℝ) : ℂ) • adjoint A (φ (⌊N⌋₊ - J))) := by
  have le : ⌊N⌋₊ - J ≤ ⌊N⌋₊ + J := by omega
  have s1 := slide (fun n => turn (n * θ) • (√(n : ℝ) : ℂ) • A (φ (n - 1))) le
  have s2 := slide (fun n => turn (n * θ - θ) • (√(n : ℝ) : ℂ) • adjoint A (φ n)) le
  have e1 : ∀ n : ℕ, turn ((n + 1 : ℕ) * θ) • (√((n + 1 : ℕ) : ℝ) : ℂ) • A (φ (n + 1 - 1)) = turn θ • turn (n * θ) • (√((n : ℝ) + 1) : ℂ) • A (φ n) := fun n => by
    rw [add_tsub_cancel_right, smul_smul (turn θ), ← turn_add]
    push_cast
    congr 2
    ring
  have e2 : ∀ n : ℕ, turn ((n + 1 : ℕ) * θ - θ) • (√((n + 1 : ℕ) : ℝ) : ℂ) • adjoint A (φ (n + 1)) = turn (n * θ) • (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1)) := fun n => by
    push_cast
    congr 2
    ring
  have e3 : ∀ n : ℕ, turn (n * θ - θ) • (√(n : ℝ) : ℂ) • adjoint A (φ n) = turn (-θ) • turn (n * θ) • (√(n : ℝ) : ℂ) • adjoint A (φ n) := fun n => by
    rw [smul_smul (turn (-θ)), ← turn_add]
    congr 2
  simp only [e1] at s1
  simp only [e2] at s2
  have s2' : ∑ n ∈ Finset.Ico (⌊N⌋₊ - J) (⌊N⌋₊ + J), turn (n * θ) • (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1)) = ∑ n ∈ Finset.Ico (⌊N⌋₊ - J) (⌊N⌋₊ + J), turn (-θ) • turn (n * θ) • (√(n : ℝ) : ℂ) • adjoint A (φ n) + (turn ((⌊N⌋₊ + J : ℕ) * θ - θ) • (√((⌊N⌋₊ + J : ℕ) : ℝ) : ℂ) • adjoint A (φ (⌊N⌋₊ + J)) - turn ((⌊N⌋₊ - J : ℕ) * θ - θ) • (√((⌊N⌋₊ - J : ℕ) : ℝ) : ℂ) • adjoint A (φ (⌊N⌋₊ - J))) := by
    rw [← Finset.sum_congr rfl fun n _ => e3 n, s2]
    abel
  have v1 : turn θ • A (view N J φ θ) = ∑ n ∈ block N J, turn θ • turn (n * θ) • A (φ n) := by
    rw [view, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul]
  have v2 : turn (-θ) • adjoint A (view N J φ θ) = ∑ n ∈ block N J, turn (-θ) • turn (n * θ) • adjoint A (φ n) := by
    rw [view, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul]
  have f0 : force N A θ (view N J φ θ) = ∑ n ∈ block N J, (√N : ℂ) • turn θ • turn (n * θ) • A (φ n) + ∑ n ∈ block N J, (√N : ℂ) • turn (-θ) • turn (n * θ) • adjoint A (φ n) := by
    show (√N : ℂ) • (turn θ • A (view N J φ θ) + turn (-θ) • adjoint A (view N J φ θ)) = _
    rw [v1, v2, smul_add, Finset.smul_sum, Finset.smul_sum]
  have d1 : ∀ n : ℕ, turn θ • turn (n * θ) • ((√((n : ℝ) + 1) - √N : ℝ) : ℂ) • A (φ n) = turn θ • turn (n * θ) • (√((n : ℝ) + 1) : ℂ) • A (φ n) - (√N : ℂ) • turn θ • turn (n * θ) • A (φ n) := fun n => by
    push_cast
    module
  have d2 : ∀ n : ℕ, turn (-θ) • turn (n * θ) • ((√(n : ℝ) - √N : ℝ) : ℂ) • adjoint A (φ n) = turn (-θ) • turn (n * θ) • (√(n : ℝ) : ℂ) • adjoint A (φ n) - (√N : ℂ) • turn (-θ) • turn (n * θ) • adjoint A (φ n) := fun n => by
    push_cast
    module
  rw [rest, f0, pushed]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [Finset.smul_sum, Finset.smul_sum, Finset.sum_congr rfl fun n _ => d1 n, Finset.sum_congr rfl fun n _ => d2 n, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  unfold block
  rw [s1, s2']
  abel

/-- **Schrödinger's equation on the dial.** Along the course of the wave the state of the matter changes by its own energy `h`, by the force of the classical wave, and by the rest. This is exact. -/
theorem view_moves {f E : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) (N : ℝ) (J : ℕ) (t : ℝ) :
    HasDerivAt (fun t => turn (-E * t) • view N J φ (f * t)) (-Complex.I • ((h + force N A (f * t)) (turn (-E * t) • view N J φ (f * t)) + turn (-E * t) • rest N J A φ (f * t))) t := by
  have tm : ∀ a t : ℝ, HasDerivAt (fun t => turn (a * t)) ((a * Complex.I : ℂ) * turn (a * t)) t := fun a t => by
    have k := ((((hasDerivAt_id t).const_mul a).ofReal_comp).mul_const Complex.I).cexp
    refine k.congr_deriv ?_
    simp only [turn, id, mul_one]
    ring
  have shape : ∀ t, turn (-E * t) • view N J φ (f * t) = ∑ n ∈ block N J, turn ((f * n - E) * t) • φ n := fun t => by
    rw [view, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul, ← turn_add]
    congr 2
    ring
  have d : HasDerivAt (fun t => ∑ n ∈ block N J, turn ((f * n - E) * t) • φ n) (∑ n ∈ block N J, (((f * n - E : ℝ) * Complex.I : ℂ) * turn ((f * n - E) * t)) • φ n) t := HasDerivAt.fun_sum fun n _ => (tm (f * n - E) t).smul_const (φ n)
  rw [← funext shape] at d
  refine d.congr_deriv ?_
  have whole : (h + force N A (f * t)) (turn (-E * t) • view N J φ (f * t)) + turn (-E * t) • rest N J A φ (f * t) = h (turn (-E * t) • view N J φ (f * t)) + turn (-E * t) • pushed N J A φ (f * t) := by
    rw [ContinuousLinearMap.add_apply, map_smul (force N A (f * t)), rest, smul_sub]
    abel
  rw [whole, shape, map_sum, pushed, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : turn (-E * t) * turn (n * (f * t)) = turn ((f * n - E) * t) := by rw [← turn_add]; congr 1; ring
  rw [← s.rule n, map_smul, smul_smul (turn (-E * t)), e]
  push_cast
  module

theorem far {N : ℝ} (N0 : 0 ≤ N) {J : ℕ} (J2 : 2 ≤ J) (le : (J : ℝ) ≤ N) : (J : ℝ) / 2 ≤ away N (⌊N⌋₊ - J - 1) ∧ (J : ℝ) / 2 ≤ away N (⌊N⌋₊ - J) ∧ (J : ℝ) / 2 ≤ away N (⌊N⌋₊ + J - 1) ∧ (J : ℝ) / 2 ≤ away N (⌊N⌋₊ + J) ∧ ∀ n ∉ block N J, (J : ℝ) / 2 ≤ away N n := by
  have j : (2 : ℝ) ≤ J := by exact_mod_cast J2
  have a := Nat.floor_le N0
  have b := Nat.lt_floor_add_one N
  have c : J ≤ ⌊N⌋₊ := Nat.le_floor le
  have low : ∀ n : ℕ, n ≤ ⌊N⌋₊ - J → (J : ℝ) / 2 ≤ away N n := fun n hn => by
    have : (n : ℝ) + J ≤ ⌊N⌋₊ := by exact_mod_cast (by omega : n + J ≤ ⌊N⌋₊)
    have := neg_abs_le ((n : ℝ) - N)
    unfold away
    linarith
  have high : ∀ n : ℕ, ⌊N⌋₊ + J ≤ n + 1 → (J : ℝ) / 2 ≤ away N n := fun n hn => by
    have : (⌊N⌋₊ : ℝ) + J ≤ n + 1 := by exact_mod_cast hn
    have := le_abs_self ((n : ℝ) - N)
    unfold away
    linarith
  refine ⟨low _ (by omega), low _ le_rfl, high _ (by omega), high _ (by omega), fun n hn => ?_⟩
  rw [block, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
  rcases hn with hn | hn
  · exact low n hn.le
  · exact high n (by omega)

/-- What is known about the numbers of quanta, in the form that is used here. -/
def Near (N C : ℝ) (φ : ℕ → W) : Prop := ∀ n, ‖φ n‖ * √(away N n) ^ 6 ≤ C

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem Near.at_most {N C : ℝ} {φ : ℕ → W} (near : Near N C φ) (n : ℕ) : away N n * ‖φ n‖ ≤ C * (away N n ^ 2)⁻¹ ∧ ‖φ n‖ ≤ C * (away N n ^ 2)⁻¹ ∧ √(away N n) * ‖φ n‖ ≤ C * (away N n ^ 2)⁻¹ := by
  have a := away_one N n
  have w := Real.sq_sqrt (zero_le_one.trans a)
  have k := near n
  have e : √(away N n) ^ 6 = away N n ^ 3 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, w]
  rw [e] at k
  have p : away N n * ‖φ n‖ ≤ C * (away N n ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have r : √(away N n) ≤ away N n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have q := norm_nonneg (φ n)
  exact ⟨p, le_trans (by nlinarith) p, (mul_le_mul_of_nonneg_right r q).trans p⟩

omit [CompleteSpace W] in
/-- One term at an end of the block. -/
theorem end_small {N C G a : ℝ} {φ : ℕ → W} (near : Near N C φ) (N0 : 0 ≤ N) (C0 : 0 ≤ C) (G0 : 0 ≤ G) (a0 : 0 ≤ a) (hG : a * √(N + 1) ≤ G) {J : ℕ} (J0 : 0 < J) {n m : ℕ} (next : √(away N n) ≤ 2 * √(away N m)) (hm : (J : ℝ) / 2 ≤ away N m) (B : W →L[ℂ] W) (hB : ‖B‖ ≤ a) (x : ℝ) : ‖turn x • (√(n : ℝ) : ℂ) • B (φ m)‖ ≤ 8 * G * C * (1 / (J : ℝ) ^ 2) := by
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  rw [norm_smul, norm_smul, turn_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := (B.le_opNorm (φ m)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have h2 := strength_le a0 N0 hG n
  have h3 : a * √(n : ℝ) ≤ a * √((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) a0
  have h4 := mul_le_mul_of_nonneg_left next G0
  have h5 : (away N m ^ 2)⁻¹ ≤ 4 * (1 / (J : ℝ) ^ 2) := by
    have := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm 2)
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  have h6 := (near.at_most m).2.2
  calc √(n : ℝ) * ‖B (φ m)‖ ≤ √(n : ℝ) * (a * ‖φ m‖) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = a * √(n : ℝ) * ‖φ m‖ := by ring
    _ ≤ G * (2 * √(away N m)) * ‖φ m‖ := mul_le_mul_of_nonneg_right (h3.trans (h2.trans h4)) (norm_nonneg _)
    _ = 2 * G * (√(away N m) * ‖φ m‖) := by ring
    _ ≤ 2 * G * (C * (4 * (1 / (J : ℝ) ^ 2))) := mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h5 C0)) (by positivity)
    _ = _ := by ring

omit [CompleteSpace W] in
/-- A sum with the small differences of the roots. -/
theorem roots_small {N C G a S : ℝ} {φ : ℕ → W} (near : Near N C φ) (N0 : 0 < N) (C0 : 0 ≤ C) (a0 : 0 ≤ a) (hG : a * √(N + 1) ≤ G) (B : W →L[ℂ] W) (hB : ‖B‖ ≤ a) (T : Finset ℕ) (hS : ∑ n ∈ T, (away N n ^ 2)⁻¹ ≤ S) {q : ℕ → ℝ} (q0 : ∀ n, 0 ≤ q n) (hq : ∀ n, |q n - N| ≤ away N n) (θ x : ℝ) : ‖turn x • ∑ n ∈ T, turn (n * θ) • ((√(q n) - √N : ℝ) : ℂ) • B (φ n)‖ ≤ G * C * S * (1 / N) := by
  have r0 : 0 < √N := Real.sqrt_pos.mpr N0
  have aG : a / √N ≤ G * (1 / N) := by
    have : a * √N ≤ G := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) a0).trans hG
    rw [div_le_iff₀ r0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ N0]
    nlinarith [Real.mul_self_sqrt N0.le]
  have root : ∀ n, |√(q n) - √N| ≤ away N n / √N := fun n => by
    rw [le_div_iff₀ r0]
    refine le_trans ?_ (hq n)
    have e : q n - N = (√(q n) - √N) * (√(q n) + √N) := by nlinarith [Real.mul_self_sqrt (q0 n), Real.mul_self_sqrt N0.le]
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact le_trans (by linarith [Real.sqrt_nonneg (q n)]) (le_abs_self _)
  have G0 : 0 ≤ G := le_trans (by positivity) hG
  rw [norm_smul, turn_norm, one_mul]
  refine (norm_sum_le_of_le _ (n := fun n => a / √N * (C * (away N n ^ 2)⁻¹)) fun n _ => ?_).trans ?_
  · rw [norm_smul, norm_smul, turn_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (B.le_opNorm (φ n)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have h2 := mul_le_mul (root n) h1 (norm_nonneg _) (div_nonneg (zero_le_one.trans (away_one N n)) r0.le)
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (near.at_most n).1 (by positivity : 0 ≤ a / √N)
    refine le_trans (le_of_eq ?_) h3
    ring
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left hS C0
    have h5 := mul_le_mul aG h4 (mul_nonneg C0 (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    refine h5.trans (le_of_eq ?_)
    ring

/-- **The rest is small at every angle of the dial.** -/
theorem rest_small {N C G S : ℝ} {φ : ℕ → W} {A : W →L[ℂ] W} (near : Near N C φ) (N0 : 0 < N) (C0 : 0 ≤ C) (hG : ‖A‖ * √(N + 1) ≤ G) {J : ℕ} (J2 : 2 ≤ J) (le : (J : ℝ) ≤ N) (hS : ∑ n ∈ block N J, (away N n ^ 2)⁻¹ ≤ S) (S0 : 0 ≤ S) (θ : ℝ) : ‖rest N J A φ θ‖ ≤ G * C * (2 * S + 32) * (1 / N + 1 / (J : ℝ) ^ 2) := by
  have G0 : 0 ≤ G := le_trans (by positivity) hG
  have sA : ‖adjoint A‖ ≤ ‖A‖ := (LinearIsometryEquiv.norm_map adjoint A).le
  have q1 : ∀ n : ℕ, |(n : ℝ) + 1 - N| ≤ away N n := fun n => by
    have := abs_add_le ((n : ℝ) - N) 1
    rw [abs_one] at this
    unfold away
    rw [show (n : ℝ) + 1 - N = n - N + 1 by ring]
    linarith
  have q2 : ∀ n : ℕ, |(n : ℝ) - N| ≤ away N n := fun n => by unfold away; linarith
  have r1 := roots_small near N0 C0 (norm_nonneg A) hG A le_rfl (block N J) hS (q := fun n => (n : ℝ) + 1) (fun n => by positivity) q1 θ θ
  have r2 := roots_small near N0 C0 (norm_nonneg A) hG (adjoint A) sA (block N J) hS (q := fun n => (n : ℝ)) (fun n => by positivity) q2 θ (-θ)
  obtain ⟨f1, f2, f3, f4, -⟩ := far N0.le J2 le
  have J0 : 0 < J := by omega
  have same : ∀ n, √(away N n) ≤ 2 * √(away N n) := fun n => by linarith [Real.sqrt_nonneg (away N n)]
  have e1 := end_small near N0.le C0 G0 (norm_nonneg A) hG J0 (root_next (away_next N (⌊N⌋₊ - J)).2.1) f1 A le_rfl ((⌊N⌋₊ - J : ℕ) * θ)
  have e2 := end_small near N0.le C0 G0 (norm_nonneg A) hG J0 (root_next (away_next N (⌊N⌋₊ + J)).2.1) f3 A le_rfl ((⌊N⌋₊ + J : ℕ) * θ)
  have e3 := end_small near N0.le C0 G0 (norm_nonneg A) hG J0 (same (⌊N⌋₊ + J)) f4 (adjoint A) sA ((⌊N⌋₊ + J : ℕ) * θ - θ)
  have e4 := end_small near N0.le C0 G0 (norm_nonneg A) hG J0 (same (⌊N⌋₊ - J)) f2 (adjoint A) sA ((⌊N⌋₊ - J : ℕ) * θ - θ)
  rw [rest_eq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add r1 r2)) ((norm_sub_le _ _).trans (add_le_add e1 e2)))) ((norm_sub_le _ _).trans (add_le_add e3 e4))).trans ?_)
  have u : 0 ≤ 1 / N := by positivity
  have v : 0 ≤ 1 / (J : ℝ) ^ 2 := by positivity
  have gc := mul_nonneg G0 C0
  nlinarith [mul_nonneg gc u, mul_nonneg (mul_nonneg gc S0) v]

#print axioms slide
#print axioms rest_eq
#print axioms view_moves
#print axioms far
#print axioms Near.at_most
#print axioms end_small
#print axioms roots_small
#print axioms rest_small
end Wavecourse
