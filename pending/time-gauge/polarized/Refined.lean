import Sturdy

/- **From smooth spacetimes to rings.** At one moment let a smooth wave and clocks obey Einstein's equations between the axis and a mirror. The file takes their values on `n` rings. These values obey the law of the rings up to an error that is as small as the width of a ring, with a constant that depends only on the size of the wave, of its derivatives, and of the space. The rates of the clocks on the rings and the speed of light are right up to such an error too. -/
namespace Refined
open Finset Rings Sturdy

/-- **A wave with heavy clocks at one moment.** `ψ` is the height of the wave and `p` its speed, `ψ'`, `ψ''` and `p'` are derivatives along the distance, `a` is the change of `p` in time. `G` is the energy of the waves outside, `L` is the speed of light. The clocks have the energy `e r` for each step of `r`, and the rate `exp (-G - ψ)`. The number `M` bounds everything. -/
structure Profile (R E M : ℝ) (e ψ ψ' ψ'' p p' G L a : ℝ → ℝ) : Prop where
  dψ : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt ψ (ψ' r) (Set.Icc 0 R) r
  dψ' : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt ψ' (ψ'' r) (Set.Icc 0 R) r
  dp : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt p (p' r) (Set.Icc 0 R) r
  dG : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt G (-(r * (p r ^ 2 + ψ' r ^ 2))) (Set.Icc 0 R) r
  dL : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt L (-(e r * Real.exp (-G r - ψ r))) (Set.Icc 0 R) r
  law : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt (fun r => r * L r * ψ' r) (r * a r - e r * Real.exp (-G r - ψ r) / 2) (Set.Icc 0 R) r
  axis : ψ' 0 = 0
  whole : L 0 = Real.exp (-G 0)
  mirror : ψ R = 0 ∧ p R = 0 ∧ G R = 0
  heavy : ∀ r ∈ Set.Icc 0 R, 0 ≤ e r ∧ e r ≤ E
  up : ∀ r ∈ Set.Icc 0 R, 0 ≤ G r
  size : ∀ r ∈ Set.Icc 0 R, |ψ r| ≤ M ∧ |ψ' r| ≤ M ∧ |ψ'' r| ≤ M ∧ |p r| ≤ M ∧ |p' r| ≤ M ∧ |L r| ≤ M ∧ |a r| ≤ M
  even : ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |ψ'' r - ψ'' s| ≤ M * |r - s| ∧ |a r - a s| ≤ M * |r - s| ∧ |e r - e s| ≤ M * |r - s|

section slopes
variable {R : ℝ} {f f' : ℝ → ℝ} (hf : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt f (f' r) (Set.Icc 0 R) r)
include hf

theorem change {C : ℝ} (hC : ∀ r ∈ Set.Icc 0 R, |f' r| ≤ C) {x y : ℝ} (hx : x ∈ Set.Icc 0 R) (hy : y ∈ Set.Icc 0 R) : |f y - f x| ≤ C * |y - x| :=
  (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le hf hC hx hy

/-- The change is the slope at any point between, up to the square of the step. -/
theorem change_two {C : ℝ} (hC : ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |f' r - f' s| ≤ C * |r - s|) (C0 : 0 ≤ C) {x y z : ℝ} (hx : 0 ≤ x) (xz : x ≤ z) (zy : z ≤ y) (hy : y ≤ R) : |f y - f x - (y - x) * f' z| ≤ C * (y - x) ^ 2 := by
  have sub : Set.Icc x y ⊆ Set.Icc 0 R := Set.Icc_subset_Icc hx hy
  have zI : z ∈ Set.Icc 0 R := sub ⟨xz, zy⟩
  have d : ∀ r ∈ Set.Icc x y, HasDerivWithinAt (fun r => f r - f' z * r) (f' r - f' z) (Set.Icc x y) r := fun r hr =>
    (((hf r (sub hr)).mono sub).fun_sub ((hasDerivWithinAt_id r _).const_mul (f' z))).congr_deriv (by rw [mul_one])
  have b : ∀ r ∈ Set.Icc x y, ‖f' r - f' z‖ ≤ C * (y - x) := fun r hr => (hC r (sub hr) z zI).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hr.1, zy], by linarith [hr.2, xz]⟩) C0)
  have xy := xz.trans zy
  have k := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le d b (Set.left_mem_Icc.mpr xy) (Set.right_mem_Icc.mpr xy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr xy)] at k
  calc |f y - f x - (y - x) * f' z| = |f y - f' z * y - (f x - f' z * x)| := by congr 1; ring
    _ ≤ _ := k.trans_eq (by ring)

/-- Around the middle of the step the error is of the third order. -/
theorem change_three {f'' : ℝ → ℝ} (hf' : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt f' (f'' r) (Set.Icc 0 R) r) {C : ℝ} (hC : ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |f'' r - f'' s| ≤ C * |r - s|) (C0 : 0 ≤ C) {c h : ℝ} (h0 : 0 ≤ h) (lo : 0 ≤ c - h) (hi : c + h ≤ R) : |f (c + h) - f (c - h) - 2 * h * f' c| ≤ 2 * C * h ^ 3 := by
  have up : ∀ s ∈ Set.Icc 0 h, c + s ∈ Set.Icc 0 R := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have down : ∀ s ∈ Set.Icc 0 h, c - s ∈ Set.Icc 0 R := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have d : ∀ s ∈ Set.Icc 0 h, HasDerivWithinAt (fun s => f (c + s) - f (c - s) - 2 * s * f' c) (f' (c + s) + f' (c - s) - 2 * f' c) (Set.Icc 0 h) s := fun s hs => by
    have a := (hf _ (up s hs)).comp s (((hasDerivWithinAt_id s (Set.Icc 0 h)).const_add c)) fun u hu => up u hu
    have b := (hf _ (down s hs)).comp s (((hasDerivWithinAt_id s (Set.Icc 0 h)).const_sub c)) fun u hu => down u hu
    have c' := ((hasDerivWithinAt_id s (Set.Icc 0 h)).const_mul 2).mul_const (f' c)
    exact ((a.fun_sub b).fun_sub c').congr_deriv (by ring)
  have b : ∀ s ∈ Set.Icc 0 h, ‖f' (c + s) + f' (c - s) - 2 * f' c‖ ≤ 2 * C * h ^ 2 := fun s hs => by
    have b1 := change_two hf' hC C0 (x := c) (y := c + s) (z := c) (by linarith) le_rfl (by linarith [hs.1]) (up s hs).2
    have b2 := change_two hf' hC C0 (x := c - s) (y := c) (z := c) (down s hs).1 (by linarith [hs.1]) le_rfl (by linarith)
    have e : f' (c + s) + f' (c - s) - 2 * f' c = (f' (c + s) - f' c - (c + s - c) * f'' c) - (f' c - f' (c - s) - (c - (c - s)) * f'' c) := by ring
    rw [Real.norm_eq_abs, e]
    refine (abs_sub _ _).trans ((add_le_add b1 b2).trans ?_)
    have : s ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    calc C * (c + s - c) ^ 2 + C * (c - (c - s)) ^ 2 = 2 * C * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have k := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le d b (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0)
  simp only [add_zero, sub_zero, sub_self, mul_zero, zero_mul] at k
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at k
  exact k.trans_eq (by ring)
end slopes

/-- The distance of the ring `j` from the axis. -/
noncomputable def site (d : ℝ) (j : ℕ) : ℝ := (j + 1 / 2) * d

section fit
variable {R E M : ℝ} {e ψ ψ' ψ'' p p' G L a : ℝ → ℝ} (P : Profile R E M e ψ ψ' ψ'' p p' G L a) (R0 : 0 < R)
include P R0

theorem good : 0 ≤ M ∧ 0 ≤ E := ⟨(abs_nonneg _).trans (P.size 0 ⟨le_rfl, R0.le⟩).1, (P.heavy 0 ⟨le_rfl, R0.le⟩).1.trans (P.heavy 0 ⟨le_rfl, R0.le⟩).2⟩

/-- The energy of the waves for each step of the distance is bounded, and it changes slowly. -/
theorem energy : (∀ r ∈ Set.Icc 0 R, |-(r * (p r ^ 2 + ψ' r ^ 2))| ≤ 2 * M ^ 2 * R) ∧ ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |-(r * (p r ^ 2 + ψ' r ^ 2)) - -(s * (p s ^ 2 + ψ' s ^ 2))| ≤ (2 * M ^ 2 + 4 * M ^ 2 * R) * |r - s| := by
  obtain ⟨M0, E0⟩ := good P R0
  have sq : ∀ x : ℝ, |x| ≤ M → x ^ 2 ≤ M ^ 2 := fun x hx => sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have tw : ∀ r ∈ Set.Icc 0 R, 0 ≤ p r ^ 2 + ψ' r ^ 2 ∧ p r ^ 2 + ψ' r ^ 2 ≤ 2 * M ^ 2 := fun r hr => ⟨by positivity, by linarith [sq _ (P.size r hr).2.2.2.1, sq _ (P.size r hr).2.1]⟩
  refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
  · rw [abs_neg, abs_of_nonneg (mul_nonneg hr.1 (tw r hr).1)]
    calc r * (p r ^ 2 + ψ' r ^ 2) ≤ R * (2 * M ^ 2) := mul_le_mul hr.2 (tw r hr).2 (tw r hr).1 R0.le
      _ = _ := by ring
  · have two : ∀ x y D : ℝ, |x| ≤ M → |y| ≤ M → |x - y| ≤ M * D → |x ^ 2 - y ^ 2| ≤ 2 * M ^ 2 * D := fun x y D hx hy h => by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
      refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add hx hy)) h (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have q1 := two _ _ _ (P.size r hr).2.2.2.1 (P.size s hs).2.2.2.1 (change P.dp (fun x hx => (P.size x hx).2.2.2.2.1) hs hr)
    have q2 := two _ _ _ (P.size r hr).2.1 (P.size s hs).2.1 (change P.dψ' (fun x hx => (P.size x hx).2.2.1) hs hr)
    have e : -(r * (p r ^ 2 + ψ' r ^ 2)) - -(s * (p s ^ 2 + ψ' s ^ 2)) = -((r - s) * (p r ^ 2 + ψ' r ^ 2) + s * ((p r ^ 2 - p s ^ 2) + (ψ' r ^ 2 - ψ' s ^ 2))) := by ring
    rw [e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (tw r hr).1, abs_of_nonneg hs.1]
    have b1 := mul_le_mul_of_nonneg_left (tw r hr).2 (abs_nonneg (r - s))
    have b2 : s * |(p r ^ 2 - p s ^ 2) + (ψ' r ^ 2 - ψ' s ^ 2)| ≤ R * (2 * M ^ 2 * |r - s| + 2 * M ^ 2 * |r - s|) := mul_le_mul hs.2 ((abs_add_le _ _).trans (add_le_add q1 q2)) (abs_nonneg _) R0.le
    linarith

/-- The rate of a clock is bounded, and it changes slowly with the distance. -/
theorem pace : (∀ r ∈ Set.Icc 0 R, Real.exp (-G r - ψ r) ≤ Real.exp M) ∧ ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |Real.exp (-G r - ψ r) - Real.exp (-G s - ψ s)| ≤ Real.exp M * (2 * M ^ 2 * R + M) * |r - s| := by
  have b : ∀ r ∈ Set.Icc 0 R, -G r - ψ r ≤ M := fun r hr => by linarith [P.up r hr, (abs_le.mp (P.size r hr).1).1]
  refine ⟨fun r hr => Real.exp_le_exp.mpr (b r hr), fun r hr s hs => (expo (b r hr) (b s hs)).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (Real.exp_pos _).le
  have c1 := change P.dG (energy P R0).1 hs hr
  have c2 := change P.dψ (fun x hx => (P.size x hx).2.1) hs hr
  rw [show -G r - ψ r - (-G s - ψ s) = -((G r - G s) + (ψ r - ψ s)) by ring, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add c1 c2).trans_eq (by ring))

/-- The weight of the clocks, times their rate, for each step of the distance. -/
theorem load : (∀ r ∈ Set.Icc 0 R, |-(e r * Real.exp (-G r - ψ r))| ≤ E * Real.exp M) ∧ ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |-(e r * Real.exp (-G r - ψ r)) - -(e s * Real.exp (-G s - ψ s))| ≤ (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M))) * |r - s| := by
  obtain ⟨M0, E0⟩ := good P R0
  obtain ⟨c1, c2⟩ := pace P R0
  refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
  · rw [abs_neg, abs_of_nonneg (mul_nonneg (P.heavy r hr).1 (Real.exp_pos _).le)]
    exact mul_le_mul (P.heavy r hr).2 (c1 r hr) (Real.exp_pos _).le E0
  · rw [show -(e r * Real.exp (-G r - ψ r)) - -(e s * Real.exp (-G s - ψ s)) = -((e r - e s) * Real.exp (-G r - ψ r) + e s * (Real.exp (-G r - ψ r) - Real.exp (-G s - ψ s))) by ring, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (P.heavy s hs).1]
    have b1 := mul_le_mul (P.even r hr s hs).2.2 (c1 r hr) (Real.exp_pos _).le (mul_nonneg M0 (abs_nonneg (r - s)))
    have b2 := mul_le_mul (P.heavy s hs).2 (c2 r hr s hs) (abs_nonneg _) E0
    linarith
end fit

/-- Constants of the approximation. -/
noncomputable def cA (R M : ℝ) : ℝ := (2 * M ^ 2 + 4 * M ^ 2 * R) + 2 * M ^ 2 * R + M ^ 2

noncomputable def cB (R E M : ℝ) : ℝ := (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M))) + E * (Real.exp M * (R * cA R M))

noncomputable def cC (R E M : ℝ) : ℝ := R * cA R M + 2 * M ^ 2 * R + R * cB R E M

noncomputable def cD (R E M : ℝ) : ℝ := cC R E M + 2 * (E * Real.exp M)

/-- **The constant for the error of the rings.** -/
noncomputable def cF (R E M : ℝ) : ℝ := M * cD R E M + (M * cD R E M + M * cB R E M)
  + ((M + R * M + (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M)))) + 2 * (R * M ^ 2) + (4 * M * R * cC R E M + R * M * cB R E M) + E * (Real.exp M * (R * cA R M)))

theorem cA_pos {R M : ℝ} (R0 : 0 < R) : 0 ≤ cA R M := by unfold cA; positivity

theorem cB_pos {R E M : ℝ} (R0 : 0 < R) (E0 : 0 ≤ E) (M0 : 0 ≤ M) : 0 ≤ cB R E M := by have := cA_pos (M := M) R0; unfold cB; positivity

theorem cC_pos {R E M : ℝ} (R0 : 0 < R) (E0 : 0 ≤ E) (M0 : 0 ≤ M) : 0 ≤ cC R E M := by have := cA_pos (M := M) R0; have := cB_pos R0 E0 M0; unfold cC; positivity

section grid
variable {R E M : ℝ} {e ψ ψ' ψ'' p p' G L a : ℝ → ℝ} (P : Profile R E M e ψ ψ' ψ'' p p' G L a) {d : ℝ} (d0 : 0 < d) {n : ℕ} (hR : (n + 1 / 2) * d = R)
  {ψ₀ p₀ : ℕ → ℝ} (hψ : ∀ j, j ≤ n → ψ₀ j = ψ (site d j)) (hp : ∀ j, j ≤ n → p₀ j = p (site d j))

include d0 hR in
theorem radius : 0 < R := by rw [← hR]; positivity

include d0 hR in
theorem site_in {j : ℕ} (hj : j ≤ n) : site d j ∈ Set.Icc 0 R := by
  have : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact ⟨by unfold site; positivity, by rw [← hR, site]; exact mul_le_mul_of_nonneg_right (by linarith) d0.le⟩

include d0 hR in
theorem edge_in {j : ℕ} (hj : j ≤ n) : (j : ℝ) * d ∈ Set.Icc 0 R := by
  have : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact ⟨by positivity, by rw [← hR]; exact mul_le_mul_of_nonneg_right (by linarith) d0.le⟩

theorem site_next (d : ℝ) (j : ℕ) : site d (j + 1) = site d j + d := by unfold site; push_cast; ring

theorem site_mid (d : ℝ) (j : ℕ) : site d j = ((j + 1 : ℕ) : ℝ) * d - d / 2 ∧ site d (j + 1) = ((j + 1 : ℕ) : ℝ) * d + d / 2 ∧ site d j = (j : ℝ) * d + d / 2 := by unfold site; push_cast; exact ⟨by ring, by ring, by ring⟩

include P d0 hR hψ

/-- The step of the height between two rings, from the slope in the middle. -/
theorem rung {j : ℕ} (jn : j < n) : |ψ₀ (j + 1) - ψ₀ j - d * ψ' (((j + 1 : ℕ) : ℝ) * d)| ≤ M * d ^ 3 := by
  obtain ⟨M0, -⟩ := good P (radius d0 hR)
  obtain ⟨s1, s2, -⟩ := site_mid d j
  have i1 := site_in d0 hR jn.le
  have i2 := site_in d0 hR (Nat.succ_le_of_lt jn)
  have k := change_three P.dψ P.dψ' (fun r hr s hs => (P.even r hr s hs).1) M0 (c := ((j + 1 : ℕ) : ℝ) * d) (h := d / 2) (by linarith) (by rw [← s1]; exact i1.1) (by rw [← s2]; exact i2.2)
  rw [← s1, ← s2, ← hψ j jn.le, ← hψ (j + 1) jn, show 2 * (d / 2) = d by ring] at k
  refine k.trans ?_
  have : 0 ≤ M * d ^ 3 := by positivity
  linarith

theorem rung' {j : ℕ} (jn : j < n) : |ψ₀ (j + 1) - ψ₀ j - d * ψ' (site d j)| ≤ M * d ^ 2 ∧ |ψ₀ (j + 1) - ψ₀ j| ≤ M * d := by
  obtain ⟨M0, -⟩ := good P (radius d0 hR)
  have i1 := site_in d0 hR jn.le
  have i2 := site_in d0 hR (Nat.succ_le_of_lt jn)
  have k := change_two P.dψ (fun r hr s hs => change P.dψ' (fun x hx => (P.size x hx).2.2.1) hs hr) M0 i1.1 le_rfl (by rw [site_next]; linarith) i2.2
  have l := change P.dψ (fun x hx => (P.size x hx).2.1) i1 i2
  rw [site_next, add_sub_cancel_left, ← site_next, ← hψ j jn.le, ← hψ (j + 1) jn] at k l
  rw [abs_of_pos d0] at l
  exact ⟨k, l⟩

include hp in
/-- The energy of the waves on one ring. -/
theorem cell {j : ℕ} (jn : j < n) : |swing d ψ₀ p₀ j - (G (site d j) - G (site d (j + 1)))| ≤ cA R M * d ^ 2 := by
  have R0 := radius d0 hR
  obtain ⟨M0, -⟩ := good P R0
  have i1 := site_in d0 hR jn.le
  have i2 := site_in d0 hR (Nat.succ_le_of_lt jn)
  have k := change_two P.dG (energy P R0).2 (by positivity) i1.1 le_rfl (by rw [site_next]; linarith) i2.2
  rw [site_next, add_sub_cancel_left, ← site_next] at k
  obtain ⟨r1, r2⟩ := rung' P d0 hR hψ jn
  set D := ψ₀ (j + 1) - ψ₀ j
  set u := ψ' (site d j)
  have hu : |u| ≤ M := (P.size _ i1).2.1
  have jd : ((j : ℝ) + 1) * d ≤ R := by have := (edge_in d0 hR (Nat.succ_le_of_lt jn)).2; push_cast at this; exact this
  have b1 : |((j : ℝ) + 1) * ((D - d * u) * (D + d * u))| ≤ 2 * M ^ 2 * R * d ^ 2 := by
    have q : |D + d * u| ≤ 2 * M * d := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos d0]
      nlinarith
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < j + 1)]
    calc ((j : ℝ) + 1) * (|D - d * u| * |D + d * u|) ≤ ((j : ℝ) + 1) * (M * d ^ 2 * (2 * M * d)) := mul_le_mul_of_nonneg_left (mul_le_mul r1 q (abs_nonneg _) (by positivity)) (by positivity)
      _ = 2 * M ^ 2 * (((j : ℝ) + 1) * d) * d ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left jd (by positivity)) (sq_nonneg _)
  have b2 : |d ^ 2 * u ^ 2 / 2| ≤ M ^ 2 * d ^ 2 := by
    have : u ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg d), mul_nonneg (sq_nonneg M) (sq_nonneg d)]
  have s : swing d ψ₀ p₀ j - (G (site d j) - G (site d (j + 1))) = (G (site d (j + 1)) - G (site d j) - d * -(site d j * (p (site d j) ^ 2 + u ^ 2))) + ((j : ℝ) + 1) * ((D - d * u) * (D + d * u)) + d ^ 2 * u ^ 2 / 2 := by
    rw [swing, hp j jn.le, wt]
    simp only [site]
    ring
  rw [s]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k b1)) b2).trans_eq ?_)
  rw [cA]; ring

include hp in
theorem above_fit {j : ℕ} (hj : j ≤ n) : |above d n ψ₀ p₀ j - G (site d j)| ≤ R * cA R M * d := by
  have R0 := radius d0 hR
  have c0 := cA_pos (M := M) R0
  have last : site d n = R := hR
  have t : ∑ i ∈ Ico j n, (G (site d i) - G (site d (i + 1))) = G (site d j) := by
    have := sum_Ico_sub (fun i => -G (site d i)) hj
    simp only [last, P.mirror.2.2] at this
    calc _ = ∑ i ∈ Ico j n, (-G (site d (i + 1)) - -G (site d i)) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; ring
  rw [above, ← t, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => cell P d0 hR hψ hp (mem_Ico.mp hi).2).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  have nd := (edge_in d0 hR le_rfl).2
  calc ((n - j : ℕ) : ℝ) * (cA R M * d ^ 2) ≤ n * (cA R M * d ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n j) (by positivity)
    _ = (n * d) * (cA R M * d) := by ring
    _ ≤ R * (cA R M * d) := mul_le_mul_of_nonneg_right nd (by positivity)
    _ = _ := by ring

include hp in
/-- **The rates of the clocks on the rings** are the rates in the smooth spacetime, up to the width of a ring. -/
theorem slow_fit {j : ℕ} (hj : j ≤ n) : |slow d n ψ₀ p₀ j - Real.exp (-G (site d j) - ψ (site d j))| ≤ Real.exp M * (R * cA R M) * d := by
  have i1 := site_in d0 hR hj
  have b := (abs_le.mp (P.size _ i1).1).1
  have u := above_pos (n := n) d0 ψ₀ p₀ j
  rw [slow, hψ j hj]
  refine (expo (J := M) (by linarith) (by linarith [P.up _ i1])).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (Real.exp_pos _).le
  rw [show -above d n ψ₀ p₀ j - ψ (site d j) - (-G (site d j) - ψ (site d j)) = -(above d n ψ₀ p₀ j - G (site d j)) by ring, abs_neg]
  exact above_fit P d0 hR hψ hp hj

variable {m : ℕ → ℝ} (hm : ∀ j, j ≤ n → m j = d * e (site d j))
include hp hm

theorem load_fit {j : ℕ} (hj : j ≤ n) : |m j * slow d n ψ₀ p₀ j - d * (e (site d j) * Real.exp (-G (site d j) - ψ (site d j)))| ≤ E * (Real.exp M * (R * cA R M)) * d ^ 2 := by
  have i1 := site_in d0 hR hj
  have R0 := radius d0 hR
  have c0 := cA_pos (M := M) R0
  rw [hm j hj, show d * e (site d j) * slow d n ψ₀ p₀ j - d * (e (site d j) * Real.exp (-G (site d j) - ψ (site d j))) = d * (e (site d j) * (slow d n ψ₀ p₀ j - Real.exp (-G (site d j) - ψ (site d j)))) by ring, abs_mul, abs_mul, abs_of_pos d0, abs_of_nonneg (P.heavy _ i1).1]
  calc d * (e (site d j) * |slow d n ψ₀ p₀ j - Real.exp (-G (site d j) - ψ (site d j))|) ≤ d * (E * (Real.exp M * (R * cA R M) * d)) := mul_le_mul_of_nonneg_left (mul_le_mul (P.heavy _ i1).2 (slow_fit P d0 hR hψ hp hj) (abs_nonneg _) (good P R0).2) d0.le
    _ = _ := by ring

/-- The speed of light falls at one ring as in the smooth spacetime. -/
theorem step_fit {j : ℕ} (hj : j ≤ n) {x y : ℝ} (x0 : 0 ≤ x) (xj : x ≤ site d j) (jy : site d j ≤ y) (yR : y ≤ R) (w : y - x = d) : |L y - L x + m j * slow d n ψ₀ p₀ j| ≤ cB R E M * d ^ 2 := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have k := change_two P.dL (load P R0).2 (by positivity) x0 xj jy yR
  rw [w] at k
  have l := load_fit P d0 hR hψ hp hm hj
  rw [show L y - L x + m j * slow d n ψ₀ p₀ j = (L y - L x - d * -(e (site d j) * Real.exp (-G (site d j) - ψ (site d j)))) + (m j * slow d n ψ₀ p₀ j - d * (e (site d j) * Real.exp (-G (site d j) - ψ (site d j)))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add k l).trans_eq ?_)
  rw [cB]; ring

/-- **The speed of light on the rings** is the one in the smooth spacetime, up to the width of a ring. -/
theorem speed_fit {k : ℕ} (hk : k ≤ n) : |L (k * d) - speed d n m ψ₀ p₀ k| ≤ cC R E M * d := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have a0 := cA_pos (M := M) R0
  have b0 := cB_pos R0 E0 M0
  have start : |L 0 - Real.exp (-above d n ψ₀ p₀ 0)| ≤ (R * cA R M + 2 * M ^ 2 * R) * d := by
    rw [P.whole]
    refine (expo (J := 0) (by linarith [P.up 0 ⟨le_rfl, R0.le⟩]) (neg_nonpos.mpr (above_pos d0 _ _ _))).trans ?_
    rw [Real.exp_zero, one_mul]
    refine (min_le_right _ _).trans ?_
    have i0 := site_in d0 hR (Nat.zero_le n)
    have q1 := above_fit P d0 hR hψ hp (Nat.zero_le n)
    have q2 := change P.dG (energy P R0).1 (⟨le_rfl, R0.le⟩ : (0 : ℝ) ∈ Set.Icc 0 R) i0
    rw [sub_zero, abs_of_nonneg i0.1] at q2
    have s0 : site d 0 ≤ d := by unfold site; push_cast; linarith
    have q3 : 2 * M ^ 2 * R * site d 0 ≤ 2 * M ^ 2 * R * d := mul_le_mul_of_nonneg_left s0 (by positivity)
    rw [show -G 0 - -above d n ψ₀ p₀ 0 = (above d n ψ₀ p₀ 0 - G (site d 0)) + (G (site d 0) - G 0) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith
  have go : ∀ k : ℕ, k ≤ n → |L (k * d) - speed d n m ψ₀ p₀ k| ≤ (R * cA R M + 2 * M ^ 2 * R) * d + k * (cB R E M * d ^ 2) := fun k => by
    induction k with
    | zero => intro _; simpa [speed] using start
    | succ k ih =>
      intro hk
      have i := ih (Nat.le_of_succ_le hk)
      obtain ⟨s1, -, s3⟩ := site_mid d k
      have st := step_fit P d0 hR hψ hp hm (Nat.le_of_succ_le hk) (x := k * d) (y := ((k + 1 : ℕ) : ℝ) * d) (by positivity) (by linarith) (by rw [s1]; linarith) (edge_in d0 hR hk).2 (by push_cast; ring)
      have e : speed d n m ψ₀ p₀ (k + 1) = speed d n m ψ₀ p₀ k - m k * slow d n ψ₀ p₀ k := by simp only [speed, sum_range_succ]; ring
      rw [e, show L (((k + 1 : ℕ) : ℝ) * d) - (speed d n m ψ₀ p₀ k - m k * slow d n ψ₀ p₀ k) = (L (k * d) - speed d n m ψ₀ p₀ k) + (L (((k + 1 : ℕ) : ℝ) * d) - L (k * d) + m k * slow d n ψ₀ p₀ k) by ring]
      refine (abs_add_le _ _).trans ((add_le_add i st).trans_eq ?_)
      push_cast; ring
  refine (go k hk).trans ?_
  have kd := (edge_in d0 hR hk).2
  have : (k : ℝ) * (cB R E M * d ^ 2) ≤ R * (cB R E M * d) := by
    calc (k : ℝ) * (cB R E M * d ^ 2) = (k * d) * (cB R E M * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right kd (by positivity)
  rw [cC]
  linarith

/-- The same at the rings themselves. -/
theorem ring_fit {j : ℕ} (hj : j ≤ n) : |L (site d j) - speed d n m ψ₀ p₀ (j + 1)| ≤ cD R E M * d := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have i1 := site_in d0 hR hj
  have b1 := speed_fit P d0 hR hψ hp hm hj
  have b2 := change P.dL (load P R0).1 (edge_in d0 hR hj) i1
  obtain ⟨-, -, s3⟩ := site_mid d j
  rw [show site d j - j * d = d / 2 by linarith, abs_of_pos (by linarith : 0 < d / 2)] at b2
  have b3 : |m j * slow d n ψ₀ p₀ j| ≤ E * Real.exp M * d := by
    have u := above_pos (n := n) d0 ψ₀ p₀ j
    have b := (abs_le.mp (P.size _ i1).1).1
    have k : slow d n ψ₀ p₀ j ≤ Real.exp M := Real.exp_le_exp.mpr (by rw [hψ j hj]; linarith)
    rw [hm j hj, abs_of_nonneg (mul_nonneg (mul_nonneg d0.le (P.heavy _ i1).1) (slow_pos _ _ _).le)]
    calc d * e (site d j) * slow d n ψ₀ p₀ j ≤ d * E * Real.exp M := mul_le_mul (mul_le_mul_of_nonneg_left (P.heavy _ i1).2 d0.le) k (slow_pos _ _ _).le (by positivity)
      _ = _ := by ring
  have s : speed d n m ψ₀ p₀ (j + 1) = speed d n m ψ₀ p₀ j - m j * slow d n ψ₀ p₀ j := by simp only [speed, sum_range_succ]; ring
  rw [s, show L (site d j) - (speed d n m ψ₀ p₀ j - m j * slow d n ψ₀ p₀ j) = (L (site d j) - L (j * d)) + (L (j * d) - speed d n m ψ₀ p₀ j) + m j * slow d n ψ₀ p₀ j by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b2 b1)) b3).trans ?_)
  have : 0 ≤ E * Real.exp M * d := by positivity
  rw [cD]
  linarith

omit hp hm in
/-- The slope of the wave changes slowly from ring to ring, also near the axis. -/
theorem curve_fit {j : ℕ} (jn : j < n) : |((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1))| ≤ 4 * M * wt d j := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have i1 := site_in d0 hR jn.le
  have b1 := (rung' P d0 hR hψ jn).1
  have b2 : |(j : ℝ) * ((ψ₀ (j + 1) - ψ₀ j) - (ψ₀ j - ψ₀ (j - 1)))| ≤ j * (2 * M * d ^ 2) := by
    cases j with
    | zero => simp only [Nat.cast_zero, zero_mul, abs_zero, le_refl]
    | succ j =>
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have i0 := site_in d0 hR (Nat.le_of_succ_le jn.le)
      have k := change_two P.dψ (fun r hr s hs => change P.dψ' (fun x hx => (P.size x hx).2.2.1) hs hr) M0 i0.1 (by rw [site_next]; linarith) le_rfl i1.2
      rw [site_next, add_sub_cancel_left, ← site_next, ← hψ j (Nat.le_of_succ_le jn.le), ← hψ (j + 1) jn.le] at k
      rw [Nat.add_sub_cancel, show ψ₀ (j + 1 + 1) - ψ₀ (j + 1) - (ψ₀ (j + 1) - ψ₀ j) = (ψ₀ (j + 1 + 1) - ψ₀ (j + 1) - d * ψ' (site d (j + 1))) - (ψ₀ (j + 1) - ψ₀ j - d * ψ' (site d (j + 1))) by ring]
      exact (abs_sub _ _).trans ((add_le_add b1 k).trans_eq (by ring))
  have b3 : |ψ₀ (j + 1) - ψ₀ j| ≤ M * d ^ 2 + d * (M * site d j) := by
    have q := change P.dψ' (fun x hx => (P.size x hx).2.2.1) (⟨le_rfl, R0.le⟩ : (0 : ℝ) ∈ Set.Icc 0 R) i1
    rw [P.axis, sub_zero, sub_zero, abs_of_nonneg i1.1] at q
    rw [show ψ₀ (j + 1) - ψ₀ j = (ψ₀ (j + 1) - ψ₀ j - d * ψ' (site d j)) + d * ψ' (site d j) by ring]
    refine (abs_add_le _ _).trans (add_le_add b1 ?_)
    rw [abs_mul, abs_of_pos d0]
    exact mul_le_mul_of_nonneg_left q d0.le
  rw [show ((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1)) = j * ((ψ₀ (j + 1) - ψ₀ j) - (ψ₀ j - ψ₀ (j - 1))) + (ψ₀ (j + 1) - ψ₀ j) by ring]
  refine (abs_add_le _ _).trans ((add_le_add b2 b3).trans ?_)
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : 0 ≤ M * d ^ 2 * (j + 1 / 2) := by positivity
  unfold wt site
  nlinarith

omit hm in
/-- The values on the rings are as smooth as the stability estimate needs. -/
theorem even_fit : Even (4 * M) d n ψ₀ p₀ := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have last : site d n = R := hR
  refine ⟨by positivity, by rw [hψ n le_rfl, last, P.mirror.1], by rw [hp n le_rfl, last, P.mirror.2.1], fun j jn => ?_, fun j jn => curve_fit P d0 hR hψ jn, fun j hj => ?_, fun j jn => ?_⟩
  · refine (rung' P d0 hR hψ jn).2.trans ?_
    nlinarith [mul_nonneg M0 d0.le]
  · rw [hp j hj]
    linarith [(P.size _ (site_in d0 hR hj)).2.2.2.1]
  · have l := change P.dp (fun x hx => (P.size x hx).2.2.2.2.1) (site_in d0 hR jn.le) (site_in d0 hR jn)
    rw [site_next, add_sub_cancel_left, ← site_next, ← hp j jn.le, ← hp (j + 1) jn, abs_of_pos d0] at l
    nlinarith [mul_nonneg M0 d0.le]

omit hp hm in
/-- The pull between two rings is the one in the smooth spacetime, up to the error of the speed of light. -/
theorem flux_fit {k : ℕ} (hk : k ≤ n) : |flux d n m ψ₀ p₀ k - k * d * L (k * d) * ψ' (k * d) + (L (k * d) - speed d n m ψ₀ p₀ k) * (k * (ψ₀ k - ψ₀ (k - 1)))| ≤ R * M ^ 2 * d ^ 2 := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have i := edge_in d0 hR hk
  rw [flux, show (k : ℝ) * speed d n m ψ₀ p₀ k * (ψ₀ k - ψ₀ (k - 1)) - k * d * L (k * d) * ψ' (k * d) + (L (k * d) - speed d n m ψ₀ p₀ k) * (k * (ψ₀ k - ψ₀ (k - 1))) = L (k * d) * (k * ((ψ₀ k - ψ₀ (k - 1)) - d * ψ' (k * d))) by ring]
  cases k with
  | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, abs_zero]; positivity
  | succ j =>
    have b := rung P d0 hR hψ (Nat.lt_of_succ_le hk)
    rw [Nat.add_sub_cancel, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j + 1) : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))]
    calc |L (((j + 1 : ℕ) : ℝ) * d)| * (((j + 1 : ℕ) : ℝ) * |ψ₀ (j + 1) - ψ₀ j - d * ψ' (((j + 1 : ℕ) : ℝ) * d)|) ≤ M * (((j + 1 : ℕ) : ℝ) * (M * d ^ 3)) := mul_le_mul (P.size _ i).2.2.2.2.2.1 (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) (by positivity) M0
      _ = (((j + 1 : ℕ) : ℝ) * d) * (M ^ 2 * d ^ 2) := by ring
      _ ≤ R * (M ^ 2 * d ^ 2) := mul_le_mul_of_nonneg_right i.2 (by positivity)
      _ = _ := by ring

/-- **The values on the rings obey the law of the rings, up to the width of a ring.** -/
theorem refined : (∀ j, j < n → |L (site d j) * p (site d j) - rise d n m ψ₀ p₀ j| ≤ cF R E M * d) ∧
    (∀ j, j < n → |(L (site d (j + 1)) * p (site d (j + 1)) - rise d n m ψ₀ p₀ (j + 1)) - (L (site d j) * p (site d j) - rise d n m ψ₀ p₀ j)| ≤ cF R E M * d * d) ∧
    ∀ j, j < n → |wt d j * a (site d j) - push d n m ψ₀ p₀ j| ≤ cF R E M * d * d := by
  have R0 := radius d0 hR
  obtain ⟨M0, E0⟩ := good P R0
  have a0 := cA_pos (M := M) R0
  have b0 := cB_pos R0 E0 M0
  have c0 := cC_pos R0 E0 M0
  have dd0 : 0 ≤ cD R E M := by unfold cD; positivity
  have t1 : 0 ≤ M * cD R E M := by positivity
  have t2 : 0 ≤ M * cB R E M := by positivity
  have t3 : 0 ≤ (M + R * M + (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M)))) + 2 * (R * M ^ 2) + (4 * M * R * cC R E M + R * M * cB R E M) + E * (Real.exp M * (R * cA R M)) := by positivity
  have lam : ∀ j, j ≤ n → L (site d j) * p (site d j) - rise d n m ψ₀ p₀ j = (L (site d j) - speed d n m ψ₀ p₀ (j + 1)) * p₀ j := fun j hj => by rw [rise, hp j hj]; ring
  have pM : ∀ j, j ≤ n → |p₀ j| ≤ M := fun j hj => by rw [hp j hj]; exact (P.size _ (site_in d0 hR hj)).2.2.2.1
  refine ⟨fun j jn => ?_, fun j jn => ?_, fun j jn => ?_⟩
  · rw [lam j jn.le, abs_mul]
    refine (mul_le_mul (ring_fit P d0 hR hψ hp hm jn.le) (pM j jn.le) (abs_nonneg _) (by positivity)).trans ?_
    calc cD R E M * d * M = M * cD R E M * d := by ring
      _ ≤ cF R E M * d := mul_le_mul_of_nonneg_right (by rw [cF]; linarith) d0.le
  · rw [lam j jn.le, lam (j + 1) jn, show (L (site d (j + 1)) - speed d n m ψ₀ p₀ (j + 1 + 1)) * p₀ (j + 1) - (L (site d j) - speed d n m ψ₀ p₀ (j + 1)) * p₀ j = (L (site d (j + 1)) - speed d n m ψ₀ p₀ (j + 1 + 1)) * (p₀ (j + 1) - p₀ j) + p₀ j * (L (site d (j + 1)) - L (site d j) + m (j + 1) * slow d n ψ₀ p₀ (j + 1)) by
      have : speed d n m ψ₀ p₀ (j + 1 + 1) = speed d n m ψ₀ p₀ (j + 1) - m (j + 1) * slow d n ψ₀ p₀ (j + 1) := by simp only [speed, sum_range_succ _ (j + 1)]; ring
      rw [this]; ring]
    have l := change P.dp (fun x hx => (P.size x hx).2.2.2.2.1) (site_in d0 hR jn.le) (site_in d0 hR jn)
    rw [site_next, add_sub_cancel_left, ← site_next, ← hp j jn.le, ← hp (j + 1) jn, abs_of_pos d0] at l
    have st := step_fit P d0 hR hψ hp hm (j := j + 1) jn (x := site d j) (y := site d (j + 1)) (site_in d0 hR jn.le).1 (by rw [site_next]; linarith) le_rfl (site_in d0 hR jn).2 (by rw [site_next]; ring)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (ring_fit P d0 hR hψ hp hm jn) l (abs_nonneg _) (by positivity)) (mul_le_mul (pM j jn.le) st (abs_nonneg _) M0)).trans ?_
    calc cD R E M * d * (M * d) + M * (cB R E M * d ^ 2) = (M * cD R E M + M * cB R E M) * d * d := by ring
      _ ≤ cF R E M * d * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [cF]; linarith) d0.le) d0.le
  · have i1 := site_in d0 hR jn.le
    obtain ⟨s1, -, s3⟩ := site_mid d j
    let φ : ℝ → ℝ := fun r => r * a r - e r * Real.exp (-G r - ψ r) / 2
    obtain ⟨l1, l2⟩ := load P R0
    have Lφ : ∀ r ∈ Set.Icc 0 R, ∀ s ∈ Set.Icc 0 R, |φ r - φ s| ≤ (M + R * M + (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M)))) * |r - s| := fun r hr s hs => by
      have q := l2 r hr s hs
      have q1 := (P.size r hr).2.2.2.2.2.2
      have q2 := (P.even r hr s hs).2.1
      have e1 : φ r - φ s = ((r - s) * a r + s * (a r - a s)) + (-(e r * Real.exp (-G r - ψ r)) - -(e s * Real.exp (-G s - ψ s))) / 2 := by simp only [φ]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have w1 : |(r - s) * a r + s * (a r - a s)| ≤ |r - s| * M + R * (M * |r - s|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs.1]
        exact add_le_add (mul_le_mul_of_nonneg_left q1 (abs_nonneg _)) (mul_le_mul hs.2 q2 (abs_nonneg _) R0.le)
      have w2 : |(-(e r * Real.exp (-G r - ψ r)) - -(e s * Real.exp (-G s - ψ s))) / 2| ≤ (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M))) * |r - s| := by
        rw [abs_div, abs_two]
        exact (half_le_self (abs_nonneg _)).trans q
      linarith
    have k := change_two P.law Lφ (by positivity) (x := j * d) (y := ((j + 1 : ℕ) : ℝ) * d) (z := site d j) (by positivity) (by linarith) (by rw [s1]; linarith) (edge_in d0 hR jn).2
    have w : ((j + 1 : ℕ) : ℝ) * d - j * d = d := by push_cast; ring
    rw [w] at k
    have f1 := flux_fit P d0 hR hψ (m := m) (p₀ := p₀) (k := j + 1) jn
    have f2 := flux_fit P d0 hR hψ (m := m) (p₀ := p₀) jn.le
    have g1 := speed_fit P d0 hR hψ hp hm (k := j + 1) jn
    have g2 := step_fit P d0 hR hψ hp hm jn.le (x := j * d) (y := ((j + 1 : ℕ) : ℝ) * d) (by positivity) (by linarith) (by rw [s1]; linarith) (edge_in d0 hR jn).2 w
    have g3 := load_fit P d0 hR hψ hp hm jn.le
    have g4 := curve_fit P d0 hR hψ jn
    have g5 : |(j : ℝ) * (ψ₀ j - ψ₀ (j - 1))| ≤ R * M := by
      cases j with
      | zero => simp only [Nat.cast_zero, zero_mul, abs_zero]; positivity
      | succ j =>
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.add_sub_cancel]
        refine (mul_le_mul_of_nonneg_left (rung' P d0 hR hψ (Nat.lt_of_succ_lt jn)).2 (Nat.cast_nonneg _)).trans ?_
        calc ((j + 1 : ℕ) : ℝ) * (M * d) = (((j + 1 : ℕ) : ℝ) * d) * M := by ring
          _ ≤ R * M := mul_le_mul_of_nonneg_right (edge_in d0 hR jn.le).2 M0
    rw [Nat.add_sub_cancel] at f1
    set μ₁ := L (((j + 1 : ℕ) : ℝ) * d) - speed d n m ψ₀ p₀ (j + 1) with hμ₁
    set μ₀ := L ((j : ℝ) * d) - speed d n m ψ₀ p₀ j with hμ₀
    have dμ : μ₁ - μ₀ = L (((j + 1 : ℕ) : ℝ) * d) - L (j * d) + m j * slow d n ψ₀ p₀ j := by
      have : speed d n m ψ₀ p₀ (j + 1) = speed d n m ψ₀ p₀ j - m j * slow d n ψ₀ p₀ j := by simp only [speed, sum_range_succ _ j]; ring
      rw [hμ₁, hμ₀, this]; ring
    rw [← dμ] at g2
    have h1 : |μ₁ * (((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1))) + (μ₁ - μ₀) * (j * (ψ₀ j - ψ₀ (j - 1)))| ≤ (4 * M * R * cC R E M + R * M * cB R E M) * d ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have w1 : wt d j ≤ R * d := by
        have := mul_le_mul_of_nonneg_right i1.2 d0.le
        rw [site] at this
        rw [wt]; linarith
      have q1 := mul_le_mul g1 (g4.trans (mul_le_mul_of_nonneg_left w1 (by positivity))) (abs_nonneg _) (by positivity)
      have q2 := mul_le_mul g2 g5 (abs_nonneg _) (by positivity)
      exact (add_le_add q1 q2).trans_eq (by ring)
    set F₁ := flux d n m ψ₀ p₀ (j + 1) with hF₁
    set F₀ := flux d n m ψ₀ p₀ j with hF₀
    have whole : wt d j * a (site d j) - push d n m ψ₀ p₀ j = -(((j + 1 : ℕ) : ℝ) * d * L (((j + 1 : ℕ) : ℝ) * d) * ψ' (((j + 1 : ℕ) : ℝ) * d) - j * d * L (j * d) * ψ' (j * d) - d * φ (site d j))
        - (F₁ - ((j + 1 : ℕ) : ℝ) * d * L (((j + 1 : ℕ) : ℝ) * d) * ψ' (((j + 1 : ℕ) : ℝ) * d) + μ₁ * (((j + 1 : ℕ) : ℝ) * (ψ₀ (j + 1) - ψ₀ j)))
        + (F₀ - j * d * L (j * d) * ψ' (j * d) + μ₀ * (j * (ψ₀ j - ψ₀ (j - 1))))
        + (μ₁ * (((j : ℝ) + 1) * (ψ₀ (j + 1) - ψ₀ j) - j * (ψ₀ j - ψ₀ (j - 1))) + (μ₁ - μ₀) * (j * (ψ₀ j - ψ₀ (j - 1))))
        - (m j * slow d n ψ₀ p₀ j - d * (e (site d j) * Real.exp (-G (site d j) - ψ (site d j)))) / 2 := by
      rw [push, ← hF₁, ← hF₀]
      simp only [φ, wt]
      push_cast
      have : (j + 1 / 2) * d ^ 2 * a (site d j) = d * (site d j * a (site d j)) := by simp only [site]; ring
      rw [this]
      ring
    rw [whole]
    have z5 : |(m j * slow d n ψ₀ p₀ j - d * (e (site d j) * Real.exp (-G (site d j) - ψ (site d j)))) / 2| ≤ E * (Real.exp M * (R * cA R M)) * d ^ 2 := by
      rw [abs_div, abs_two]
      exact (half_le_self (abs_nonneg _)).trans g3
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_neg _).le.trans k) f1)) f2)) h1)) z5).trans ?_)
    calc _ = ((M + R * M + (M * Real.exp M + E * (Real.exp M * (2 * M ^ 2 * R + M)))) + 2 * (R * M ^ 2) + (4 * M * R * cC R E M + R * M * cB R E M) + E * (Real.exp M * (R * cA R M))) * d * d := by ring
      _ ≤ cF R E M * d * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [cF]; linarith) d0.le) d0.le
end grid

#print axioms change
#print axioms change_two
#print axioms change_three
#print axioms good
#print axioms energy
#print axioms pace
#print axioms load
#print axioms cA_pos
#print axioms cB_pos
#print axioms cC_pos
#print axioms radius
#print axioms site_in
#print axioms edge_in
#print axioms site_next
#print axioms site_mid
#print axioms rung
#print axioms rung'
#print axioms cell
#print axioms above_fit
#print axioms slow_fit
#print axioms load_fit
#print axioms step_fit
#print axioms speed_fit
#print axioms ring_fit
#print axioms curve_fit
#print axioms even_fit
#print axioms flux_fit
#print axioms refined
end Refined
