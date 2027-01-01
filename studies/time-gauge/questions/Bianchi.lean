import Curved

/- The curved universes of general relativity that are the same at every place. `α` is the logarithm of the size, the other quantities say how much more space expands in one direction than in another, and what the fields are. -/
namespace Bianchi
open Kasner MeasureTheory Flight Walls Founded Curved
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem back (a : I) : -dir a ≠ 0 := fun h => by
  have := congrFun h a
  simp [dir] at this

/-- **Near the volume zero everything else fades away.** Let `W` be at most `C e ^ (k α + b ∑ |x i|)` for small sizes, with any `k > 0`. The sum is over all other quantities. Then `W` fades away on the way to the volume zero. -/
theorem born {W : (I → ℝ) → ℂ} {a : I} {C k b : ℝ} (k0 : 0 < k) (h : ∀ x, x a ≤ 0 → ‖W x‖ ≤ C * Real.exp (k * x a + b * ∑ i ∈ Finset.univ.erase a, |x i|)) : Fading W (-dir a) := by
  refine fading (s := fun v => k * v a + |b| * ∑ i ∈ Finset.univ.erase a, |v i|) (C := |C|) (T := 0) (by fun_prop) ?_ fun t t0 v hv => ?_
  · have : ∑ i ∈ Finset.univ.erase a, |(-dir a : I → ℝ) i| = 0 := Finset.sum_eq_zero fun i hi => by simp [dir, Finset.ne_of_mem_erase hi]
    show k * (-dir a : I → ℝ) a + |b| * ∑ i ∈ Finset.univ.erase a, |(-dir a : I → ℝ) i| < 0
    rw [this]; simp [dir, k0]
  · have S0 : 0 ≤ ∑ i ∈ Finset.univ.erase a, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have va : v a ≤ 0 := by
      by_contra q; push_neg at q
      have := mul_pos k0 q; have := mul_nonneg (abs_nonneg b) S0; linarith
    have e : ∑ i ∈ Finset.univ.erase a, |(t • v) i| = t * ∑ i ∈ Finset.univ.erase a, |v i| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg t0]
    refine (h (t • v) (mul_nonpos_of_nonneg_of_nonpos t0 va)).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _))
    rw [e, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) (mul_nonneg t0 S0)]

/-- The curvature of a closed universe that expands at different rates in different directions (Bianchi IX, the "Mixmaster" universe). The quantities are `α`, `β₊`, `β₋` and a field `φ`. -/
noncomputable def nine (x : Fin 4 → ℝ) : ℝ :=
  Real.exp (4 * x 0) * (1 / 3 * Real.exp (-8 * x 1) - 4 / 3 * Real.exp (-2 * x 1) * Real.cosh (2 * √3 * x 2) + 2 / 3 * Real.exp (4 * x 1) * (Real.cosh (4 * √3 * x 2) - 1))

theorem root : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem cosh_le {q : ℝ} (q0 : 0 ≤ q) (q2 : q ≤ 8) (y : ℝ) : Real.cosh (q * y) ≤ Real.exp (8 * |y|) := by
  have m : ∀ z, |z| ≤ q * |y| → Real.exp z ≤ Real.exp (8 * |y|) := fun z hz => Real.exp_le_exp.mpr ((le_abs_self z).trans (hz.trans (mul_le_mul_of_nonneg_right q2 (abs_nonneg y))))
  have a := m (q * y) (by rw [abs_mul, abs_of_nonneg q0])
  have b := m (-(q * y)) (by rw [abs_neg, abs_mul, abs_of_nonneg q0])
  rw [Real.cosh_eq]; linarith

theorem one_cosh (y : ℝ) : 1 ≤ Real.cosh y := by
  have a := Real.add_one_le_exp y
  have b := Real.add_one_le_exp (-y)
  rw [Real.cosh_eq]; linarith

/-- The curvature fades away on the way to the volume zero. -/
theorem nine_fades (κ : ℝ) : Fading (fun x => ((κ * nine x : ℝ) : ℂ)) (-dir (0 : Fin 4)) := by
  refine born (C := |κ| * 3) (k := 4) (b := 8) (by norm_num) fun x _ => ?_
  have s : ∑ i ∈ Finset.univ.erase (0 : Fin 4), |x i| = |x 1| + |x 2| + |x 3| := by
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [s, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let E := Real.exp (8 * |x 1| + 8 * |x 2|)
  have E0 : 0 < E := Real.exp_pos _
  have one : ∀ {r}, |r| ≤ 8 → Real.exp (r * x 1) ≤ Real.exp (8 * |x 1|) := fun {r} hr => Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)))
  have a : Real.exp (-8 * x 1) ≤ E := (one (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith [abs_nonneg (x 2)]))
  have r0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have r2 := root
  have b : Real.exp (-2 * x 1) * Real.cosh (2 * √3 * x 2) ≤ E := by
    show _ ≤ Real.exp (8 * |x 1| + 8 * |x 2|)
    rw [Real.exp_add]; exact mul_le_mul (one (by norm_num)) (cosh_le (by positivity) (by linarith) _) (Real.cosh_pos _).le (Real.exp_pos _).le
  have c : Real.exp (4 * x 1) * Real.cosh (4 * √3 * x 2) ≤ E := by
    show _ ≤ Real.exp (8 * |x 1| + 8 * |x 2|)
    rw [Real.exp_add]; exact mul_le_mul (one (by norm_num)) (cosh_le (by positivity) (by linarith) _) (Real.cosh_pos _).le (Real.exp_pos _).le
  have a0 := Real.exp_pos (-8 * x 1)
  have b0 := mul_pos (Real.exp_pos (-2 * x 1)) (Real.cosh_pos (2 * √3 * x 2))
  have c0 := Real.exp_pos (4 * x 1)
  have c1 : Real.exp (4 * x 1) ≤ Real.exp (4 * x 1) * Real.cosh (4 * √3 * x 2) := le_mul_of_one_le_right c0.le (one_cosh _)
  have u : |1 / 3 * Real.exp (-8 * x 1) - 4 / 3 * Real.exp (-2 * x 1) * Real.cosh (2 * √3 * x 2) + 2 / 3 * Real.exp (4 * x 1) * (Real.cosh (4 * √3 * x 2) - 1)| ≤ 3 * E := by
    rw [abs_le]; constructor <;> nlinarith
  unfold nine
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (4 * x 0) * (3 * E) := mul_le_mul_of_nonneg_left u (Real.exp_pos _).le
    _ = 3 * Real.exp (4 * x 0 + (8 * |x 1| + 8 * |x 2|)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg (x 3)])) (by norm_num)

/-- The energy of a field that acts on itself through `P`, for a volume `e ^ (3 α)`. A constant part of `P` is a cosmological constant. It fades away on the way to the volume zero, if `P` grows at most like an exponential function. -/
theorem field_fades {a f : I} (ne : f ≠ a) {P : ℝ → ℝ} {C b : ℝ} (b0 : 0 ≤ b) (hP : ∀ y, |P y| ≤ C * Real.exp (b * |y|)) : Fading (fun x => ((Real.exp (6 * x a) * P (x f) : ℝ) : ℂ)) (-dir a) := by
  refine born (C := C) (k := 6) (b := b) (by norm_num) fun x _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add]
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hP 0); rwa [abs_zero, mul_zero, Real.exp_zero, mul_one] at this
  have m : |x f| ≤ ∑ i ∈ Finset.univ.erase a, |x i| := Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ f⟩)
  calc _ ≤ Real.exp (6 * x a) * (C * Real.exp (b * |x f|)) := mul_le_mul_of_nonneg_left (hP _) (Real.exp_pos _).le
    _ ≤ Real.exp (6 * x a) * (C * Real.exp (b * ∑ i ∈ Finset.univ.erase a, |x i|)) := by gcongr
    _ = _ := by ring

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

/-- **The Mixmaster universe.** Closed, curved, with different rates of expansion in different directions, empty or with a field that acts on itself in any way `P` that grows at most exponentially, for instance a field with a mass, and with any cosmological constant. -/
theorem mixmaster {j : State (volume : Measure (Fin 4 → ℝ)) →ₗᵢ[ℂ] J} (dense : DenseRange j) (κ : ℝ) {P : ℝ → ℝ} (cP : Continuous P) {C b : ℝ} (b0 : 0 ≤ b) (hP : ∀ y, |P y| ≤ C * Real.exp (b * |y|)) :
    Emerges j (rule ![-1, 1, 1, 1] fun x => κ * nine x + Real.exp (6 * x 0) * P (x 3)) :=
  Curved.emerges dense (by unfold nine; fun_prop) (fun i => by fin_cases i <;> norm_num) (back 0) (((nine_fades κ).add (field_fades (a := 0) (f := 3) (by decide) b0 hP)).congr fun x => by push_cast; ring)

/-- **The closed universe that expands evenly**, with a field that acts on itself in any way `P` that grows at most exponentially, and any cosmological constant. For `κ < 0` space is closed, for `κ > 0` it is open. -/
theorem even {j : State (volume : Measure (Fin 2 → ℝ)) →ₗᵢ[ℂ] J} (dense : DenseRange j) (κ : ℝ) {P : ℝ → ℝ} (cP : Continuous P) {C b : ℝ} (b0 : 0 ≤ b) (hP : ∀ y, |P y| ≤ C * Real.exp (b * |y|)) :
    Emerges j (rule ![-1, 1] fun x => κ * Real.exp (4 * x 0) + Real.exp (6 * x 0) * P (x 1)) :=
  Curved.emerges dense (by fun_prop) (fun i => by fin_cases i <;> norm_num) (back 0) (((born (W := fun x : Fin 2 → ℝ => ((κ * Real.exp (4 * x 0) : ℝ) : ℂ)) (a := 0) (C := |κ|) (k := 4) (b := 0) (by norm_num) fun x _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), zero_mul, add_zero]).add (field_fades (a := 0) (f := 1) (by decide) b0 hP)).congr fun x => by push_cast; ring)

#print axioms born
#print axioms nine_fades
#print axioms field_fades
#print axioms mixmaster
#print axioms even
end Bianchi
