import Universe

/- Which gravitational waves the statement for every solution covers: waves of
   short length, and three kinds of exact waves of the full theory. -/
namespace Kinds
open Filter Topology Complex Packet Paths Runs Fixed Level Smooth Shapes
open scoped ContDiff

/-- **Waves as oscillators.** Each amplitude x has the energy a x². -/
noncomputable def springs {n : ℕ} (a : Fin n → ℝ) (x : Shape n) : ℝ := ∑ j, a j * x j ^ 2

theorem coord {n : ℕ} (j : Fin n) : ContDiff ℝ ∞ fun x : Shape n => x j := (EuclideanSpace.proj j : Shape n →L[ℝ] ℝ).contDiff

theorem coord_line {n : ℕ} (i j : Fin n) (x : Shape n) : HasDerivAt (fun t : ℝ => (x + t • axis j) i) (if i = j then 1 else 0) 0 := by
  have : (fun t : ℝ => (x + t • axis j) i) = fun t => x i + t * (if i = j then 1 else 0) := by
    funext t; simp [axis, EuclideanSpace.single_apply]
  rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i)

theorem springs_smooth {n : ℕ} (a : Fin n → ℝ) : ContDiff ℝ ∞ (springs a) := ContDiff.sum fun j _ => contDiff_const.mul ((coord j).pow 2)

theorem springs_tilt {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (x : Shape n) : tilt (springs a) (axis j) x = a j * (2 * x j) := by
  have h : HasDerivAt (fun t : ℝ => springs a (x + t • axis j)) (∑ i, a i * (2 * x i * (if i = j then 1 else 0))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := ((coord_line i j x).pow 2).const_mul (a i)
    simpa using this
  have := (along ((springs_smooth a).of_le (WithTop.coe_le_coe.mpr le_top)) (axis j) x).unique h
  refine this.trans ?_
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (fun h => absurd (Finset.mem_univ j) h)]; simp

/-- The energy of oscillators is steep enough where it is large. -/
theorem springs_steep {n : ℕ} {a : Fin n → ℝ} (a0 : ∀ j, 0 ≤ a j) (j : Fin n) (x : Shape n) : 0 ≤ springs a x ∧ |tilt (springs a) (axis j) x| ≤ (1 + ∑ i, a i) * (springs a x + 1) := by
  have p : ∀ i ∈ Finset.univ, 0 ≤ a i * x i ^ 2 := fun i _ => mul_nonneg (a0 i) (sq_nonneg _)
  have u0 : 0 ≤ springs a x := Finset.sum_nonneg p
  have s1 := Finset.single_le_sum p (Finset.mem_univ j)
  have s2 := Finset.single_le_sum (f := a) (fun i _ => a0 i) (Finset.mem_univ j)
  have s0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => a0 i
  refine ⟨u0, ?_⟩
  rw [springs_tilt, abs_mul, abs_of_nonneg (a0 j)]
  have h : |2 * x j| ≤ x j ^ 2 + 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x j + 1)], by nlinarith [sq_nonneg (x j - 1)]⟩
  have h1 := mul_le_mul_of_nonneg_left h (a0 j)
  change a j * x j ^ 2 ≤ springs a x at s1
  nlinarith [mul_nonneg s0 u0]

/-! ## Exact waves of the full theory -/

theorem g_smooth : ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧ ContDiff ℝ ∞ g₃ :=
  ⟨(contDiff_const.mul ((coord 0).add (contDiff_const.mul (coord 1)))).exp, (contDiff_const.mul ((coord 0).sub (contDiff_const.mul (coord 1)))).exp, (contDiff_const.mul (contDiff_const.mul (coord 0))).exp⟩

theorem bent_smooth (a b c : ℝ) : ContDiff ℝ ∞ (bent a b c) := by
  obtain ⟨h1, h2, h3⟩ := g_smooth
  have k1 := contDiff_const (c := a) |>.mul h1
  have k2 := contDiff_const (c := b) |>.mul h2
  have k3 := contDiff_const (c := c) |>.mul h3
  exact contDiff_const.mul (((k1.pow 2).add (k2.pow 2)).add (k3.pow 2) |>.sub (contDiff_const.mul (((k1.mul k2).add (k2.mul k3)).add (k3.mul k1))))

/-- How fast each stretch factor changes with the amplitude j. -/
noncomputable def grade₁ (j : Fin 2) : ℝ := if j = 0 then 2 else 2 * Real.sqrt 3
noncomputable def grade₂ (j : Fin 2) : ℝ := if j = 0 then 2 else -(2 * Real.sqrt 3)
noncomputable def grade₃ (j : Fin 2) : ℝ := if j = 0 then -4 else 0

theorem grades (j : Fin 2) : |grade₁ j| ≤ 4 ∧ |grade₂ j| ≤ 4 ∧ |grade₃ j| ≤ 4 := by
  have h0 := Real.sqrt_nonneg 3
  have h : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  unfold grade₁ grade₂ grade₃
  refine ⟨?_, ?_, ?_⟩ <;> split <;> rw [abs_le] <;> constructor <;> linarith

theorem g_line (j : Fin 2) (x : Shape 2) : HasDerivAt (fun t : ℝ => g₁ (x + t • axis j)) (grade₁ j * g₁ x) 0 ∧ HasDerivAt (fun t : ℝ => g₂ (x + t • axis j)) (grade₂ j * g₂ x) 0 ∧
    HasDerivAt (fun t : ℝ => g₃ (x + t • axis j)) (grade₃ j * g₃ x) 0 := by
  have d0 := coord_line 0 j x
  have d1 := coord_line 1 j x
  refine ⟨?_, ?_, ?_⟩
  · refine (((d0.add (d1.const_mul (Real.sqrt 3))).const_mul 2).exp).congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.add_apply, g₁, grade₁]
    fin_cases j <;> simp <;> ring
  · refine (((d0.sub (d1.const_mul (Real.sqrt 3))).const_mul 2).exp).congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.sub_apply, g₂, grade₂]
    fin_cases j <;> simp <;> ring
  · refine (((d0.const_mul (-2)).const_mul 2).exp).congr_deriv ?_
    simp only [zero_smul, add_zero, g₃, grade₃]
    fin_cases j <;> simp
    ring

theorem bent_tilt (a b c : ℝ) (j : Fin 2) (x : Shape 2) : tilt (bent a b c) (axis j) x =
    1 / 2 * (2 * grade₁ j * (a * g₁ x) ^ 2 + 2 * grade₂ j * (b * g₂ x) ^ 2 + 2 * grade₃ j * (c * g₃ x) ^ 2 -
      2 * ((grade₁ j + grade₂ j) * (a * g₁ x * (b * g₂ x)) + (grade₂ j + grade₃ j) * (b * g₂ x * (c * g₃ x)) + (grade₃ j + grade₁ j) * (c * g₃ x * (a * g₁ x)))) := by
  obtain ⟨h1, h2, h3⟩ := g_line j x
  have k1 := h1.const_mul a
  have k2 := h2.const_mul b
  have k3 := h3.const_mul c
  have h := (((((k1.pow 2).add (k2.pow 2)).add (k3.pow 2)).sub ((((k1.mul k2).add (k2.mul k3)).add (k3.mul k1)).const_mul 2)).const_mul (1 / 2))
  refine (along ((bent_smooth a b c).of_le (WithTop.coe_le_coe.mpr le_top)) (axis j) x).unique (h.congr_deriv ?_)
  simp only [zero_smul, add_zero]; push_cast; ring

/-- If no two of the numbers a, b, c have the same sign, the energy is steep only
    where it is large. -/
theorem bent_steep {a b c : ℝ} (h1 : a * b ≤ 0) (h2 : b * c ≤ 0) (h3 : c * a ≤ 0) (j : Fin 2) (x : Shape 2) : 0 ≤ bent a b c x ∧ |tilt (bent a b c) (axis j) x| ≤ 8 * bent a b c x := by
  have p1 : 0 < g₁ x := Real.exp_pos _
  have p2 : 0 < g₂ x := Real.exp_pos _
  have p3 : 0 < g₃ x := Real.exp_pos _
  obtain ⟨d1, d2, d3⟩ := grades j
  rw [bent_tilt, bent]
  have q1 : 0 ≤ -(a * g₁ x * (b * g₂ x)) := by nlinarith [mul_pos p1 p2]
  have q2 : 0 ≤ -(b * g₂ x * (c * g₃ x)) := by nlinarith [mul_pos p2 p3]
  have q3 : 0 ≤ -(c * g₃ x * (a * g₁ x)) := by nlinarith [mul_pos p3 p1]
  have s1 := sq_nonneg (a * g₁ x)
  have s2 := sq_nonneg (b * g₂ x)
  have s3 := sq_nonneg (c * g₃ x)
  rw [abs_le] at d1 d2 d3
  revert q1 q2 q3 s1 s2 s3
  generalize a * g₁ x * (b * g₂ x) = e₁
  generalize b * g₂ x * (c * g₃ x) = e₂
  generalize c * g₃ x * (a * g₁ x) = e₃
  generalize (a * g₁ x) ^ 2 = f₁
  generalize (b * g₂ x) ^ 2 = f₂
  generalize (c * g₃ x) ^ 2 = f₃
  intro q1 q2 q3 s1 s2 s3
  refine ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg s1 (by linarith : 0 ≤ grade₁ j + 4), mul_nonneg s2 (by linarith : 0 ≤ grade₂ j + 4), mul_nonneg s3 (by linarith : 0 ≤ grade₃ j + 4),
      mul_nonneg q1 (by linarith : 0 ≤ grade₁ j + grade₂ j + 8), mul_nonneg q2 (by linarith : 0 ≤ grade₂ j + grade₃ j + 8), mul_nonneg q3 (by linarith : 0 ≤ grade₃ j + grade₁ j + 8)]
  · nlinarith [mul_nonneg s1 (by linarith : 0 ≤ 4 - grade₁ j), mul_nonneg s2 (by linarith : 0 ≤ 4 - grade₂ j), mul_nonneg s3 (by linarith : 0 ≤ 4 - grade₃ j),
      mul_nonneg q1 (by linarith : 0 ≤ 8 - (grade₁ j + grade₂ j)), mul_nonneg q2 (by linarith : 0 ≤ 8 - (grade₂ j + grade₃ j)), mul_nonneg q3 (by linarith : 0 ≤ 8 - (grade₃ j + grade₁ j))]

/-! ## Both are tame -/

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {k low M m : ℝ} {k0 : 0 < k} {low0 : 0 ≤ low}

theorem springs_tame {a : Fin n → ℝ} (a0 : ∀ j, 0 ≤ a j) {hU : ContDiff ℝ 2 (springs a)} {above : ∀ x, -low ≤ springs a x} :
    Tame (Ours.ours (ι := ι) M m k0 low0 hU above) 1 (1 + ∑ i, a i) where
  smooth := springs_smooth a
  one x := by
    have : 0 ≤ springs a x := Finset.sum_nonneg fun i _ => mul_nonneg (a0 i) (sq_nonneg _)
    show 1 ≤ springs a x + 1; linarith
  G0 := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => a0 i)
  steep j x := (springs_steep a0 j x).2

/-- The kinds of space I, II and VI, with waves of any strength. -/
theorem bent_tame {a b c l : ℝ} (h1 : a * b ≤ 0) (h2 : b * c ≤ 0) (h3 : c * a ≤ 0) (l0 : 0 ≤ l) {hU : ContDiff ℝ 2 fun x => l * bent a b c x} {above : ∀ x, -low ≤ l * bent a b c x} :
    Tame (Ours.ours (ι := ι) M m k0 low0 hU above) 1 8 where
  smooth := contDiff_const.mul (bent_smooth a b c)
  one x := by
    have := mul_nonneg l0 (bent_steep h1 h2 h3 0 x).1
    show 1 ≤ l * bent a b c x + 1; linarith
  G0 := by norm_num
  steep j x := by
    have e : tilt (fun x => l * bent a b c x) (axis j) x = l * tilt (bent a b c) (axis j) x :=
      (along ((contDiff_const.mul (bent_smooth a b c)).of_le (WithTop.coe_le_coe.mpr le_top)) (axis j) x).unique ((along ((bent_smooth a b c).of_le (WithTop.coe_le_coe.mpr le_top)) (axis j) x).const_mul l)
    show |tilt (fun x => l * bent a b c x) (axis j) x| ≤ 8 * (l * bent a b c x + 1)
    rw [e, abs_mul, abs_of_nonneg l0]
    have := mul_le_mul_of_nonneg_left (bent_steep h1 h2 h3 j x).2 l0
    linarith

/-- These are three of the kinds. -/
theorem three : ∀ t ∈ ({(0, 0, 0), (1, 0, 0), (1, -1, 0)} : Set (ℝ × ℝ × ℝ)), t ∈ kinds ∧ t.1 * t.2.1 ≤ 0 ∧ t.2.1 * t.2.2 ≤ 0 ∧ t.2.2 * t.1 ≤ 0 := by
  rintro t (rfl | rfl | rfl) <;> simp [kinds]

#print axioms springs_steep
#print axioms bent_tilt
#print axioms bent_steep
#print axioms springs_tame
#print axioms bent_tame
#print axioms three
end Kinds
