import Spread
import Universe
import Kinds

/- All six kinds of homogeneous space have a fair shape energy, and what else
   acts in a universe like ours is mild. -/
namespace Fairly
open Filter Topology Complex Packet Paths Exact Runs Fixed Trial Equation Smooth Level Stands Slopes Undress Actual Weigh Spread Shapes Kinds
open scoped ContDiff

/-! ## What else acts is mild -/

section mild
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {D : ℝ → Shape n → V →L[ℂ] V} {Ψ Ψ' : ℝ → Shape n → V} {d p m : ℝ}

/-- **The disturbance of every smooth solution is mild**, if what else acts on
    the matter is gentle. -/
theorem mild (hD : Gentle D d p) (a : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) :
    Mild w (amp w Ψ) (rest w D Ψ) ((d * (3 + n) + own w) / w.k) m := by
  have k0 := w.k0
  have q1 := w.q1
  have d0 := hD.d0
  have o0 : 0 ≤ own w := by simp only [own]; have : 0 ≤ w.q := by linarith
                            positivity
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have R := Equation.runs hD.smooth.cont a
  have ok : ∀ s, 0 < s → Ok (amp w Ψ s) := fun s s0 => ⟨(amp_smooth hΨ).slice s0, (R.good s0).1⟩
  have sq : ∀ s : ℝ, 0 < s → w.q / 2 / s * (w.q / 2 / s + 1 / s) = own w * s ^ (-2 : ℝ) := fun s s0 => by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; simp only [own]; field_simp
  have P : ∀ {s : ℝ}, 0 < s → ∀ p : ℝ, 0 < s ^ p := fun h p => Real.rpow_pos_of_pos h p
  have b3 : ∀ {s : ℝ}, 0 < s → 0 ≤ w.b₃ s := fun h => (Holds.b_pos (w := w) h).2.2
  have oD : ∀ s, 0 < s → Ok fun x => D s x (amp w Ψ s x) := fun s s0 => on_ok (hD.smooth.slice s0) (ok s s0)
  have oκ : ∀ s, 0 < s → Ok fun x => ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • amp w Ψ s x := fun s s0 => (ok s s0).smul _
  have re : ∀ s, 0 < s → rest w D Ψ s = fun x => ((w.b₃ s : ℝ) : ℂ) • (D s x (amp w Ψ s x) + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • amp w Ψ s x) := fun s s0 => by
    funext x; rw [rest, sq s s0]
  -- one way to finish all three
  have fin : ∀ {s : ℝ}, 1 ≤ s → ∀ {X Y Z : V} {T : ℝ}, 0 ≤ T → ‖Z‖ ≤ T → ‖Y‖ ≤ (3 + n) * (d * s ^ (-p)) * T → X = ((w.b₃ s : ℝ) : ℂ) • (Y + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • Z) →
      w.pace s * ‖X‖ ≤ (d * (3 + n) + own w) / w.k * s ^ (-m) * T := fun {s} hs {X Y Z T} T0 hZ hY hX => by
    have s0 : 0 < s := by linarith
    have pc := Stands.pace_pos (w := w) s0
    have κ0 : 0 ≤ own w * s ^ (-2 : ℝ) := mul_nonneg o0 (P s0 _).le
    have h1 : ‖Y + ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) • Z‖ ≤ (d * (3 + n) * s ^ (-p) + own w * s ^ (-2 : ℝ)) * T := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_real, Real.norm_of_nonneg κ0]
      have := mul_le_mul_of_nonneg_left hZ κ0
      linarith
    have f := mul_le_mul_of_nonneg_right (fallen w (by positivity : 0 ≤ d * (3 + n)) o0 m1 m2 hs) T0
    rw [hX, norm_smul, norm_real, Real.norm_of_nonneg (b3 s0)]
    calc _ ≤ w.pace s * (w.b₃ s * ((d * (3 + n) * s ^ (-p) + own w * s ^ (-2 : ℝ)) * T)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (b3 s0)) pc.le
      _ = w.pace s * (w.b₃ s * (d * (3 + n) * s ^ (-p) + own w * s ^ (-2 : ℝ))) * T := by ring
      _ ≤ _ := f
  refine ⟨by positivity, m0, m2, fun s hs x => ?_, fun s hs j x => ?_, fun s hs x => ?_⟩
  · have s0 : 0 < s := by linarith
    refine fin hs (norm_nonneg _) le_rfl ?_ (congrFun (re s s0) x)
    have dp := mul_nonneg d0 (P s0 (-p)).le
    refine ((D s x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hD.small s hs x).trans ?_) (norm_nonneg _))
    exact le_mul_of_one_le_left dp (by linarith)
  · have s0 : 0 < s := by linarith
    have o := ok s s0
    have hM := hD.smooth.slice s0
    have dp := mul_nonneg d0 (P s0 (-p)).le
    have u := norm_nonneg (dir (axis j) (amp w Ψ s) x)
    have v := norm_nonneg (amp w Ψ s x)
    refine fin (Y := D s x (dir (axis j) (amp w Ψ s) x) + fderiv ℝ (D s) x (axis j) (amp w Ψ s x)) (Z := dir (axis j) (amp w Ψ s) x) hs (add_nonneg u v) (le_add_of_nonneg_right v) ?_ ?_
    · have h1 := ((D s x).le_opNorm (dir (axis j) (amp w Ψ s) x)).trans (mul_le_mul_of_nonneg_right (hD.small s hs x) u)
      have h2 := ((fderiv ℝ (D s) x (axis j)).le_opNorm (amp w Ψ s x)).trans (mul_le_mul_of_nonneg_right (hD.slope s hs x j) v)
      have h3 := mul_nonneg (by linarith : 0 ≤ 2 + (n : ℝ)) (mul_nonneg dp (add_nonneg u v))
      refine (norm_add_le _ _).trans ?_
      linarith
    · rw [re s s0, dir_scale (one_of ((oD s s0).add (oκ s s0)).1), dir_add (one_of (oD s s0).1) (one_of (oκ s s0).1), dir_on (op_one hM) (one_of o.1), dir_scale (one_of o.1)]
  · have s0 : 0 < s := by linarith
    have o := ok s s0
    have hM := hD.smooth.slice s0
    have dp := mul_nonneg d0 (P s0 (-p)).le
    have u := norm_nonneg (kin (amp w Ψ s) x)
    have v := norm_nonneg (amp w Ψ s x)
    have t : 0 ≤ ∑ j, ‖dir (axis j) (amp w Ψ s) x‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    refine fin (Y := kin (fun x => D s x (amp w Ψ s x)) x) (Z := kin (amp w Ψ s) x) hs (by positivity) (by linarith) ?_ ?_
    · rw [kin_on hM o.1]
      have h1 := ((D s x).le_opNorm (kin (amp w Ψ s) x)).trans (mul_le_mul_of_nonneg_right (hD.small s hs x) u)
      have h2 : ‖∑ j, ((2 : ℂ) • fderiv ℝ (D s) x (axis j) (dir (axis j) (amp w Ψ s) x) + fderiv ℝ (fun y => fderiv ℝ (D s) y (axis j)) x (axis j) (amp w Ψ s x))‖ ≤
          ∑ j, (2 * (d * s ^ (-p)) * ‖dir (axis j) (amp w Ψ s) x‖ + d * s ^ (-p) * ‖amp w Ψ s x‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        have k1 := ((fderiv ℝ (D s) x (axis j)).le_opNorm (dir (axis j) (amp w Ψ s) x)).trans (mul_le_mul_of_nonneg_right (hD.slope s hs x j) (norm_nonneg _))
        have k2 := ((fderiv ℝ (fun y => fderiv ℝ (D s) y (axis j)) x (axis j)).le_opNorm (amp w Ψ s x)).trans (mul_le_mul_of_nonneg_right (hD.curve s hs x j) v)
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith)
      have h3 : ∑ j, (2 * (d * s ^ (-p)) * ‖dir (axis j) (amp w Ψ s) x‖ + d * s ^ (-p) * ‖amp w Ψ s x‖) = 2 * (d * s ^ (-p)) * ∑ j, ‖dir (axis j) (amp w Ψ s) x‖ + n * (d * s ^ (-p) * ‖amp w Ψ s x‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h3] at h2
      refine (norm_sub_le _ _).trans ?_
      have a1 := mul_nonneg dp u
      have a2 := mul_nonneg dp t
      have a3 := mul_nonneg dp v
      have a4 := mul_nonneg n0 a1
      have a5 := mul_nonneg n0 a2
      linarith
    · have k1 := Equation.kin_scale (top_two ((oD s s0).add (oκ s s0)).1) ((w.b₃ s : ℝ) : ℂ) x
      have k2 := kin_add (top_two (oD s s0).1) (top_two o.1) ((own w * s ^ (-2 : ℝ) : ℝ) : ℂ) x
      rw [re s s0, k1, k2]

end mild

/-! ## How the shape energy of the six kinds curves -/

theorem grade_sums : (∑ j, grade₁ j ^ 2 = 16) ∧ (∑ j, grade₂ j ^ 2 = 16) ∧ (∑ j, grade₃ j ^ 2 = 16) ∧
    (∑ j, (grade₁ j + grade₂ j) ^ 2 = 16) ∧ (∑ j, (grade₂ j + grade₃ j) ^ 2 = 16) ∧ ∑ j, (grade₃ j + grade₁ j) ^ 2 = 16 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.sum_univ_two, grade₁, grade₂, grade₃] <;> norm_num <;> nlinarith

/-- The second derivative along one amplitude. -/
theorem bent_curve (a b c : ℝ) (j : Fin 2) (x : Shape 2) : tilt (tilt (bent a b c) (axis j)) (axis j) x =
    1 / 2 * (4 * grade₁ j ^ 2 * (a * g₁ x) ^ 2 + 4 * grade₂ j ^ 2 * (b * g₂ x) ^ 2 + 4 * grade₃ j ^ 2 * (c * g₃ x) ^ 2 -
      2 * ((grade₁ j + grade₂ j) ^ 2 * (a * g₁ x * (b * g₂ x)) + (grade₂ j + grade₃ j) ^ 2 * (b * g₂ x * (c * g₃ x)) + (grade₃ j + grade₁ j) ^ 2 * (c * g₃ x * (a * g₁ x)))) := by
  obtain ⟨h1, h2, h3⟩ := g_line j x
  have k1 := h1.const_mul a
  have k2 := h2.const_mul b
  have k3 := h3.const_mul c
  have h := ((((((k1.pow 2).const_mul (2 * grade₁ j)).add ((k2.pow 2).const_mul (2 * grade₂ j))).add ((k3.pow 2).const_mul (2 * grade₃ j))).sub
    (((((k1.mul k2).const_mul (grade₁ j + grade₂ j)).add ((k2.mul k3).const_mul (grade₂ j + grade₃ j))).add ((k3.mul k1).const_mul (grade₃ j + grade₁ j))).const_mul 2)).const_mul (1 / 2))
  have s := tilt_top (bent_smooth a b c) (axis j)
  have e : tilt (bent a b c) (axis j) = fun x => 1 / 2 * (2 * grade₁ j * (a * g₁ x) ^ 2 + 2 * grade₂ j * (b * g₂ x) ^ 2 + 2 * grade₃ j * (c * g₃ x) ^ 2 -
      2 * ((grade₁ j + grade₂ j) * (a * g₁ x * (b * g₂ x)) + (grade₂ j + grade₃ j) * (b * g₂ x * (c * g₃ x)) + (grade₃ j + grade₁ j) * (c * g₃ x * (a * g₁ x)))) := funext fun x => bent_tilt a b c j x
  refine (along (real_one s) (axis j) x).unique ?_
  rw [e]
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero]; push_cast; ring

/-- The three directions in which two stretch factors grow together. -/
noncomputable def way (i : Fin 3) : Shape 2 := match i with
  | 0 => !₂[2, 0]
  | 1 => !₂[-1, -Real.sqrt 3]
  | 2 => !₂[-1, Real.sqrt 3]

theorem way_norm (i : Fin 3) : ‖way i‖ = 2 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : ‖way i‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [way] <;> norm_num
  have n := norm_nonneg (way i)
  nlinarith

theorem way_expo (x : Shape 2) : expo (way 0) x ^ 2 = g₁ x * g₂ x ∧ expo (way 1) x ^ 2 = g₂ x * g₃ x ∧ expo (way 2) x ^ 2 = g₃ x * g₁ x := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [expo, ← Real.exp_nat_mul] <;> simp only [g₁, g₂, g₃] <;> rw [← Real.exp_add] <;> congr 1 <;> simp [way, PiLp.inner_apply, Fin.sum_univ_two] <;> ring

/-- **The shape energy curves upwards at most as much as itself and as the
    products of two stretch factors.** -/
theorem bent_bends (a b c : ℝ) (x : Shape 2) : ∑ j, tilt (tilt (bent a b c) (axis j)) (axis j) x ≤ 64 * bent a b c x + 48 * (|a * b| + |b * c| + |c * a|) * ∑ i, expo (way i) x ^ 2 := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := grade_sums
  obtain ⟨e1, e2, e3⟩ := way_expo x
  have p1 : 0 < g₁ x := Real.exp_pos _
  have p2 : 0 < g₂ x := Real.exp_pos _
  have p3 : 0 < g₃ x := Real.exp_pos _
  have l : ∑ j, tilt (tilt (bent a b c) (axis j)) (axis j) x = 64 * bent a b c x + 48 * (a * b * (g₁ x * g₂ x) + b * c * (g₂ x * g₃ x) + c * a * (g₃ x * g₁ x)) := by
    simp only [bent_curve]
    rw [Fin.sum_univ_two] at s1 s2 s3 s4 s5 s6 ⊢
    rw [bent]
    linear_combination 2 * (a * g₁ x) ^ 2 * s1 + 2 * (b * g₂ x) ^ 2 * s2 + 2 * (c * g₃ x) ^ 2 * s3 - (a * g₁ x * (b * g₂ x)) * s4 - (b * g₂ x * (c * g₃ x)) * s5 - (c * g₃ x * (a * g₁ x)) * s6
  rw [l, Fin.sum_univ_three, e1, e2, e3]
  have q1 := mul_pos p1 p2
  have q2 := mul_pos p2 p3
  have q3 := mul_pos p3 p1
  generalize g₁ x * g₂ x = u at *
  generalize g₂ x * g₃ x = v at *
  generalize g₃ x * g₁ x = z at *
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (a * b)) q1.le
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self (b * c)) q2.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (c * a)) q3.le
  have a1 := abs_nonneg (a * b)
  have a2 := abs_nonneg (b * c)
  have a3 := abs_nonneg (c * a)
  nlinarith [mul_nonneg a1 q2.le, mul_nonneg a1 q3.le, mul_nonneg a2 q1.le, mul_nonneg a2 q3.le, mul_nonneg a3 q1.le, mul_nonneg a3 q2.le]

#print axioms mild
#print axioms bent_curve
#print axioms way_norm
#print axioms bent_bends
end Fairly
