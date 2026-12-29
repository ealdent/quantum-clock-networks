import Heavy

/- What is left of the constraint for heavy fields at rest in a growing universe. All of it dies out faster than every power of the time. -/
namespace Residue
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Tame Mass Heavy
open scoped Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (a : K → I → ℝ)

/-- What is left of the constraint, without the phase. -/
noncomputable def waste (P : I → I → (I → ℝ) → ℝ) (W : (I ⊕ K → ℝ) → ℝ) (S : (I → ℝ) → ℝ) (d : I → ℝ) (g : (I → ℝ) → ℂ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ :=
  goes g d ζ t y + widens g d ζ t y + Complex.I * (∑ i, ∑ j, (rise i (P i j) (low y) * way a j (ship g d ζ t) y + P i j (low y) * way a i (way a j (ship g d ζ t)) y) + Complex.I * ∑ i, rise i (drive P S i) (low y) * ship g d ζ t y + 2 * Complex.I * ∑ i, drive P S i (low y) * way a i (ship g d ζ t) y
    - 1 / 2 * ∑ k, slope (Sum.inr k) (slope (Sum.inr k) (ship g d ζ t)) y + ((W y - ∑ i, rise i S (low y) * drive P S i (low y) : ℝ) : ℂ) * ship g d ζ t y)

theorem waste_law {P : I → I → (I → ℝ) → ℝ} {S : (I → ℝ) → ℝ} (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (sS : ContDiff ℝ 2 S) (W : (I ⊕ K → ℝ) → ℝ) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 g) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) :
    (goes g d ζ t y + widens g d ζ t y) * turned S y + Complex.I * law a P W (fun y => ship g d ζ t y * turned S y) y = waste a P W S d g ζ t y * turned S y := by
  rw [law_phase a even sP sS W (ship_smooth h d ζ t)]; unfold waste; ring

/-- The frequency of the field `k` with the mass `m k`, when it shrinks at the rate `b k`. -/
noncomputable def pitch (m b : K → ℝ) (k : K) : ℝ := √(m k ^ 2 - b k ^ 2)

noncomputable def tone (m b : K → ℝ) (k : K) : ℂ := (pitch m b k : ℂ) + b k * Complex.I

variable {m b : K → ℝ} {v : ℝ}

omit [Fintype K] [DecidableEq K] in
theorem pitch_pos (h : ∀ k, b k ^ 2 < m k ^ 2) (k : K) : 0 < pitch m b k := Real.sqrt_pos.mpr (by linarith [h k])

omit [Fintype K] [DecidableEq K] in
theorem tone_pos (h : ∀ k, b k ^ 2 < m k ^ 2) (k : K) : 0 < (tone m b k).re := by
  have := pitch_pos h k
  unfold tone; simpa using this

omit [Fintype K] [DecidableEq K] in
theorem tone_sq (h : ∀ k, b k ^ 2 < m k ^ 2) (k : K) : tone m b k ^ 2 = (m k : ℂ) ^ 2 + 2 * b k * Complex.I * tone m b k := by
  have q : (pitch m b k : ℂ) ^ 2 = (m k : ℂ) ^ 2 - (b k : ℂ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ m k ^ 2 - b k ^ 2 by linarith [h k])
    unfold pitch; rw [← Complex.ofReal_pow, this]; push_cast; ring
  unfold tone
  linear_combination q + (-(b k : ℂ) ^ 2) * Complex.I_sq

/-- What the edge of the cut adds. -/
noncomputable def rim (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (b : K → ℝ) (k : K) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ :=
  g (low y - t • d) * (((b k + Complex.I * ζ k) * ((t⁻¹ : ℝ) : ℂ) - ((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (y (Sum.inr k) * (slope k table (t⁻¹ • high y) * bell ζ y)) - Complex.I / 2 * (((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (slope k (slope k table) (t⁻¹ • high y) * bell ζ y))

/-- **A heavy field at rest solves its own equation in the growing universe**, but for the edge of the cut. The number `b k` is the rate at which it shrinks. -/
theorem still (h : ∀ k, b k ^ 2 < m k ^ 2) (g : (I → ℝ) → ℂ) (d : I → ℝ) (t : ℝ) (k : K) (y : I ⊕ K → ℝ) :
    b k * (y (Sum.inr k) * slope (Sum.inr k) (ship g d (tone m b) t) y + ship g d (tone m b) t y / 2) - Complex.I / 2 * slope (Sum.inr k) (slope (Sum.inr k) (ship g d (tone m b) t)) y
      + Complex.I / 2 * (m k ^ 2 * y (Sum.inr k) ^ 2) * ship g d (tone m b) t y - Complex.I / 2 * pitch m b k * ship g d (tone m b) t y
      + g (low y - t • d) * -(((t⁻¹ : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (y (Sum.inr k) * (slope k table (t⁻¹ • high y) * bell (tone m b) y)))) = rim g d (tone m b) b k t y := by
  rw [ship_high, ship_high']
  have q := tone_sq h k
  have p : (pitch m b k : ℂ) = tone m b k - b k * Complex.I := by unfold tone; ring
  rw [p]
  unfold ship rim
  linear_combination (-(Complex.I / 2) * y (Sum.inr k) ^ 2 * g (low y - t • d) * table (t⁻¹ • high y) * bell (tone m b) y) * q
    + (1 / 2 * b k * g (low y - t • d) * table (t⁻¹ • high y) * bell (tone m b) y - b k * tone m b k * y (Sum.inr k) ^ 2 * g (low y - t • d) * table (t⁻¹ • high y) * bell (tone m b) y) * Complex.I_sq

/-- The sizes grow, and the fields shrink with them. -/
theorem along {d : I → ℝ} (hb : ∀ k, b k = gain a k d) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 g) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) :
    ∑ i, (d i : ℂ) * way a i (ship g d ζ t) y = -goes g d ζ t y + ∑ k, (b k : ℂ) * (y (Sum.inr k) * slope (Sum.inr k) (ship g d ζ t) y + ship g d ζ t y / 2) := by
  unfold way goes
  rw [Finset.sum_congr rfl fun i _ => mul_add _ _ _, Finset.sum_add_distrib]
  congr 1
  · rw [neg_mul, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [ship_low h]; ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb, gain, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring

variable {A L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

/-- The energy of the fields at rest, in all. -/
noncomputable def hum (m b : K → ℝ) : ℝ := 1 / 2 * ∑ k, pitch m b k

/-- All energies together, with the masses of the fields and whatever else `X` they do. -/
noncomputable def whole (A : Finset I) (Λ : ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) (m : K → ℝ) (X : (I ⊕ K → ℝ) → ℝ) (y : I ⊕ K → ℝ) : ℝ := Hubble.energy A Λ G₁ G₀ D (low y) + 1 / 2 * ∑ k, m k ^ 2 * y (Sum.inr k) ^ 2 + X y

variable {a₀ : I} {s : ℝ}

theorem waste_eq (c : Universe A L p Λ P G₁ G₀ D) (h₀ : a₀ ∈ A) (hb : ∀ k, b k = gain a k (v • up A)) (h : ∀ k, b k ^ 2 < m k ^ 2) (v0 : 0 < v) (hv : v = 6 * p * s) (hs : Λ = 9 * p * s ^ 2) (X : (I ⊕ K → ℝ) → ℝ) {g : (I → ℝ) → ℂ} (sg : ContDiff ℝ 2 g) (t : ℝ) (y : I ⊕ K → ℝ) :
    waste a P (whole A Λ G₁ G₀ D m X) (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) (v • up A) g (tone m b) t y =
      Complex.I * ∑ i, ∑ j, (rise i (P i j) (low y) * way a j (ship g (v • up A) (tone m b) t) y + P i j (low y) * way a i (way a j (ship g (v • up A) (tone m b) t)) y)
      + ∑ i, -((rise i (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i) (low y) : ℂ) * ship g (v • up A) (tone m b) t y)
      + ∑ i, -(((2 * drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i (low y) + (v • up A) i : ℝ) : ℂ) * way a i (ship g (v • up A) (tone m b) t) y)
      + Complex.I * (((D (low y) : ℝ) : ℂ) + ((-(1 / v ^ 2) * ∑ i, rise i (tail G₁ (fun x => G₀ x + hum m b) a₀) (low y) * ∑ j, P i j (low y) * rise j (tail G₁ (fun x => G₀ x + hum m b) a₀) (low y) : ℝ) : ℂ)) * ship g (v • up A) (tone m b) t y
      + Complex.I * X y * ship g (v • up A) (tone m b) t y + ∑ k, rim g (v • up A) (tone m b) b k t y := by
  have q₀ := (c.more (hum m b)).balance h₀ v0 hv hs (low y)
  have e := along a hb sg (tone m b) t y
  have r : ∑ k, rim g (v • up A) (tone m b) b k t y = ∑ k, (b k : ℂ) * (y (Sum.inr k) * slope (Sum.inr k) (ship g (v • up A) (tone m b) t) y + ship g (v • up A) (tone m b) t y / 2) - Complex.I / 2 * ∑ k, slope (Sum.inr k) (slope (Sum.inr k) (ship g (v • up A) (tone m b) t)) y
      + Complex.I / 2 * (∑ k, (m k : ℂ) ^ 2 * y (Sum.inr k) ^ 2) * ship g (v • up A) (tone m b) t y - Complex.I / 2 * (∑ k, (pitch m b k : ℂ)) * ship g (v • up A) (tone m b) t y + widens g (v • up A) (tone m b) t y := by
    unfold widens
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (still h g (v • up A) t k y).symm
  have w : whole A Λ G₁ G₀ D m X y - ∑ i, rise i (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) (low y) * drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i (low y) = D (low y) + (-(1 / v ^ 2) * ∑ i, rise i (tail G₁ (fun x => G₀ x + hum m b) a₀) (low y) * ∑ j, P i j (low y) * rise j (tail G₁ (fun x => G₀ x + hum m b) a₀) (low y)) - hum m b + 1 / 2 * ∑ k, m k ^ 2 * y (Sum.inr k) ^ 2 + X y := by
    have x : Hubble.energy A Λ G₁ (fun x => G₀ x + hum m b) D (low y) = Hubble.energy A Λ G₁ G₀ D (low y) + hum m b := by unfold Hubble.energy; ring
    rw [x] at q₀
    unfold whole; linarith
  have q : ∑ i, -(((2 * drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i (low y) + (v • up A) i : ℝ) : ℂ) * way a i (ship g (v • up A) (tone m b) t) y) = -(2 * ∑ i, (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i (low y) : ℂ) * way a i (ship g (v • up A) (tone m b) t) y) - ∑ i, ((v • up A) i : ℂ) * way a i (ship g (v • up A) (tone m b) t) y := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [q, e, r, Finset.sum_neg_distrib]
  unfold waste
  rw [w]
  generalize ∑ i, ∑ j, ((rise i (P i j) (low y) : ℂ) * way a j (ship g (v • up A) (tone m b) t) y + P i j (low y) * way a i (way a j (ship g (v • up A) (tone m b) t)) y) = T
  generalize ∑ i, (rise i (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i) (low y) : ℂ) * ship g (v • up A) (tone m b) t y = R
  generalize ∑ i, (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) i (low y) : ℂ) * way a i (ship g (v • up A) (tone m b) t) y = Q
  generalize (-(1 / v ^ 2) * ∑ i, rise i (tail G₁ (fun x => G₀ x + hum m b) a₀) (low y) * ∑ j, P i j (low y) * rise j (tail G₁ (fun x => G₀ x + hum m b) a₀) (low y)) = B
  unfold hum
  push_cast
  linear_combination (R + 2 * Q) * Complex.I_sq

variable {r : ℝ}

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem fast_neg {F : ℝ → (I ⊕ K → ℝ) → ℂ} {d : I → ℝ} (h : Fast r d F) : Fast r d fun t y => -F t y := by
  have := (Slow.const (r := r) (d := d) (I := I) (K := K) (-1)).mul_fast h
  simpa only [neg_one_mul] using this

/-- **All that is left dies out faster than every power of the time.** -/
theorem waste_fast (c : Universe A L p Λ P G₁ G₀ D) (h₀ : a₀ ∈ A) (hb : ∀ k, b k = gain a k (v • up A)) (h : ∀ k, b k ^ 2 < m k ^ 2) (v0 : 0 < v) (hv : v = 6 * p * s) (hs : Λ = 9 * p * s ^ 2) {X : (I ⊕ K → ℝ) → ℝ} (hX : Fast r (v • up A) fun _ (y : I ⊕ K → ℝ) => (X y : ℂ)) {n : ℝ} (n0 : n < 0) (hD : Grows D (up A) n)
    {g : (I → ℝ) → ℂ} (sg : ContDiff ℝ 2 g) (cg : HasCompactSupport g) :
    Fast r (v • up A) (waste a P (whole A Λ G₁ G₀ D m X) (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) (v • up A) g (tone m b)) := by
  rw [show waste a P (whole A Λ G₁ G₀ D m X) (Hubble.wave A G₁ (fun x => G₀ x + hum m b) a₀ s v) (v • up A) g (tone m b) = _ from funext fun t => funext fun y => waste_eq a c h₀ hb h v0 hv hs X sg t y]
  have c' := c.more (hum m b)
  have pos := tone_pos h
  have st : ContDiff ℝ 2 (table (K := K)) := table_smooth
  have m0 : Mild r (v • up A) 2 (ship (K := K) g (v • up A) (tone m b)) := (part_mild 2 sg cg).mul ((cut_mild 2 st table_out).mul (bell_mild pos 2))
  have m1 : ∀ i, Mild r (v • up A) 1 fun t => way a i (ship g (v • up A) (tone m b) t) := m0.way a
  have sh := m0.slow
  have fast : ∀ {F : (I → ℝ) → ℝ} {n : ℝ}, Grows F (up A) n → n < 0 → Fast r (v • up A) fun _ (y : I ⊕ K → ℝ) => (F (low y) : ℂ) := fun q n0 => q.fast n0 v0 r
  have im := Slow.const (r := r) (d := v • up A) (I := I) (K := K) Complex.I
  have inv := (inv_mild (r := r) (d := v • up A) (I := I) (K := K) 0).slow
  refine ((((Fast.add ?_ ?_).add ?_).add ?_).add ?_).add ?_
  · refine im.mul_fast (Fast.sum _ fun i => Fast.sum _ fun j => ?_)
    exact ((fast (c.grows' i j i) (by norm_num)).mul_slow (m1 j).slow).add ((fast (c.grows i j) (by norm_num)).mul_slow ((m1 j).way a i).slow)
  · exact Fast.sum _ fun i => fast_neg ((fast (c'.even_grows' h₀ s v i) (by norm_num)).mul_slow sh)
  · exact Fast.sum _ fun i => fast_neg ((fast (c'.even_grows h₀ hv i) (by norm_num)).mul_slow (m1 i).slow)
  · exact (im.mul_fast ((fast hD n0).add (fast (c'.rest_grows h₀ v) (by norm_num)))).mul_slow sh
  · exact (im.mul_fast hX).mul_slow sh
  · refine Fast.sum _ fun k => (part_mild 0 (sg.of_le zero_le_two) cg).slow.mul_fast ?_
    have h1 : ContDiff ℝ 1 (slope k (table (K := K))) := slope_smooth (m := 1) st k
    have e₁ := edge (I := I) (r := r) (d := v • up A) pos h1.continuous (slope_out (st.of_le one_le_two) table_out k) (k := k) fun z hz => table_flat hz
    have e₂ := edge (I := I) (r := r) (d := v • up A) pos (slope_smooth (m := 0) h1 k).continuous (slope_out h1 (slope_out (st.of_le one_le_two) table_out k) k) (k := k) fun z hz => table_flat' hz k
    have i2 := inv.mul inv
    have u := Slow.mul_fast (((Slow.const (b k + Complex.I * tone m b k)).mul inv).add ((Slow.const (-1)).mul i2)) ((Slow.field k).mul_fast e₁)
    have w := Slow.mul_fast ((Slow.const (-(Complex.I / 2))).mul i2) e₂
    refine cast ?_ (u.add w)
    congr 1
    funext t y
    ring

omit [DecidableEq I] [Fintype K] in
/-- The cut widens slower and slower. -/
theorem widens_fast [Fintype K] {ζ : K → ℂ} (pos : ∀ k, 0 < (ζ k).re) {g : (I → ℝ) → ℂ} (sg : ContDiff ℝ 2 g) (cg : HasCompactSupport g) (d : I → ℝ) (r : ℝ) : Fast r d (widens g d ζ) := by
  classical
  have st : ContDiff ℝ 2 (table (K := K)) := table_smooth
  have inv := (inv_mild (r := r) (d := d) (I := I) (K := K) 0).slow
  refine (part_mild 0 (sg.of_le zero_le_two) cg).slow.mul_fast (Fast.sum _ fun k => fast_neg ?_)
  exact inv.mul_fast (inv.mul_fast ((Slow.field k).mul_fast (edge pos (slope_smooth (m := 1) st k).continuous (slope_out (st.of_le one_le_two) table_out k) (k := k) fun z hz => table_flat hz)))

#print axioms waste_eq
#print axioms waste_fast
#print axioms widens_fast
end Residue
