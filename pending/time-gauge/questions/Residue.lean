import Heavy

/- What is left of the constraint for heavy fields at rest in a growing universe. All of it dies out faster than every power of the time. -/
namespace Residue
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Tame Mass Heavy
open scoped Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (a : K → I)

/-- What is left of the constraint, without the phase. -/
noncomputable def waste (P : I → I → (I → ℝ) → ℝ) (W : (I ⊕ K → ℝ) → ℝ) (S : (I → ℝ) → ℝ) (d : I → ℝ) (g : (I → ℝ) → ℂ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ :=
  goes g d ζ t y + widens g d ζ t y + Complex.I * (∑ i, ∑ j, (rise i (P i j) (low y) * way a j (ship g d ζ t) y + P i j (low y) * way a i (way a j (ship g d ζ t)) y) + Complex.I * ∑ i, rise i (drive P S i) (low y) * ship g d ζ t y + 2 * Complex.I * ∑ i, drive P S i (low y) * way a i (ship g d ζ t) y
    - 1 / 2 * ∑ k, slope (Sum.inr k) (slope (Sum.inr k) (ship g d ζ t)) y + ((W y - ∑ i, rise i S (low y) * drive P S i (low y) : ℝ) : ℂ) * ship g d ζ t y)

theorem waste_law {P : I → I → (I → ℝ) → ℝ} {S : (I → ℝ) → ℝ} (even : ∀ i j x, P i j x = P j i x) (sP : ∀ i j, ContDiff ℝ 1 (P i j)) (sS : ContDiff ℝ 2 S) (W : (I ⊕ K → ℝ) → ℝ) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 g) (d : I → ℝ) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) :
    (goes g d ζ t y + widens g d ζ t y) * turned S y + Complex.I * law a P W (fun y => ship g d ζ t y * turned S y) y = waste a P W S d g ζ t y * turned S y := by
  rw [law_phase a even sP sS W (ship_smooth h d ζ t)]; unfold waste; ring

/-- The frequency of the field `k` with the mass `m k`, when all sizes grow at the rate `v`. -/
noncomputable def pitch (m : K → ℝ) (v : ℝ) (k : K) : ℝ := √(m k ^ 2 - (3 / 2 * v) ^ 2)

noncomputable def tone (m : K → ℝ) (v : ℝ) (k : K) : ℂ := (pitch m v k : ℂ) + 3 / 2 * v * Complex.I

variable {m : K → ℝ} {v : ℝ}

omit [Fintype K] [DecidableEq K] in
theorem pitch_pos (h : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2) (k : K) : 0 < pitch m v k := Real.sqrt_pos.mpr (by linarith [h k])

omit [Fintype K] [DecidableEq K] in
theorem tone_pos (h : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2) (k : K) : 0 < (tone m v k).re := by
  have := pitch_pos h k
  unfold tone; simpa using this

omit [Fintype K] [DecidableEq K] in
theorem tone_sq (h : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2) (k : K) : tone m v k ^ 2 = (m k : ℂ) ^ 2 + 3 * v * Complex.I * tone m v k := by
  have q : (pitch m v k : ℂ) ^ 2 = (m k : ℂ) ^ 2 - (3 / 2 * v) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ m k ^ 2 - (3 / 2 * v) ^ 2 by linarith [h k])
    unfold pitch; rw [← Complex.ofReal_pow, this]; push_cast; ring
  unfold tone
  linear_combination q + (-(9 / 4) * (v : ℂ) ^ 2) * Complex.I_sq

/-- What the edge of the cut adds. -/
noncomputable def rim (g : (I → ℝ) → ℂ) (d : I → ℝ) (ζ : K → ℂ) (v : ℝ) (k : K) (t : ℝ) (y : I ⊕ K → ℝ) : ℂ :=
  g (low y - t • d) * (((3 / 2 * v + Complex.I * ζ k) * ((t⁻¹ : ℝ) : ℂ) - ((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (y (Sum.inr k) * (slope k table (t⁻¹ • high y) * bell ζ y)) - Complex.I / 2 * (((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)) * (slope k (slope k table) (t⁻¹ • high y) * bell ζ y))

/-- **A heavy field at rest solves its own equation in the growing universe**, but for the edge of the cut. -/
theorem still (h : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2) (g : (I → ℝ) → ℂ) (d : I → ℝ) (t : ℝ) (k : K) (y : I ⊕ K → ℝ) :
    3 / 2 * v * (y (Sum.inr k) * slope (Sum.inr k) (ship g d (tone m v) t) y + ship g d (tone m v) t y / 2) - Complex.I / 2 * slope (Sum.inr k) (slope (Sum.inr k) (ship g d (tone m v) t)) y
      + Complex.I / 2 * (m k ^ 2 * y (Sum.inr k) ^ 2) * ship g d (tone m v) t y - Complex.I / 2 * pitch m v k * ship g d (tone m v) t y
      + g (low y - t • d) * -(((t⁻¹ : ℝ) : ℂ) * (((t⁻¹ : ℝ) : ℂ) * (y (Sum.inr k) * (slope k table (t⁻¹ • high y) * bell (tone m v) y)))) = rim g d (tone m v) v k t y := by
  rw [ship_high, ship_high']
  have q := tone_sq h k
  have p : (pitch m v k : ℂ) = tone m v k - 3 / 2 * v * Complex.I := by unfold tone; ring
  rw [p]
  unfold ship rim
  linear_combination (-(Complex.I / 2) * y (Sum.inr k) ^ 2 * g (low y - t • d) * table (t⁻¹ • high y) * bell (tone m v) y) * q
    + (3 / 4 * v * g (low y - t • d) * table (t⁻¹ • high y) * bell (tone m v) y - 3 / 2 * v * tone m v k * y (Sum.inr k) ^ 2 * g (low y - t • d) * table (t⁻¹ • high y) * bell (tone m v) y) * Complex.I_sq

/-- The sizes grow, and the fields shrink with them. -/
theorem along {A : Finset I} (home : ∀ k, a k ∈ A) {g : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 g) (ζ : K → ℂ) (t : ℝ) (y : I ⊕ K → ℝ) :
    ∑ i, ((v • up A) i : ℂ) * way a i (ship g (v • up A) ζ t) y = -goes g (v • up A) ζ t y + ∑ k, 3 / 2 * v * (y (Sum.inr k) * slope (Sum.inr k) (ship g (v • up A) ζ t) y + ship g (v • up A) ζ t y / 2) := by
  unfold way goes
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [neg_mul, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [ship_low h]; ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (a k) (fun i _ n => by rw [if_neg (Ne.symm n), mul_zero]) (fun n => absurd (Finset.mem_univ _) n), if_pos rfl]
    have : (v • up A) (a k) = v := by rw [Pi.smul_apply, up, if_pos (home k), smul_eq_mul, mul_one]
    rw [this]; ring

variable {A L : Finset I} {p Λ : ℝ} {P : I → I → (I → ℝ) → ℝ} {G₁ G₀ D : (I → ℝ) → ℝ}

/-- The energy of the fields at rest, in all. -/
noncomputable def hum (m : K → ℝ) (v : ℝ) : ℝ := 1 / 2 * ∑ k, pitch m v k

/-- All energies together, with the masses of the fields and whatever else `X` they do. -/
noncomputable def whole (A : Finset I) (Λ : ℝ) (G₁ G₀ D : (I → ℝ) → ℝ) (m : K → ℝ) (X : (I ⊕ K → ℝ) → ℝ) (y : I ⊕ K → ℝ) : ℝ := Hubble.energy A Λ G₁ G₀ D (low y) + 1 / 2 * ∑ k, m k ^ 2 * y (Sum.inr k) ^ 2 + X y

variable {a₀ : I} {s : ℝ}

theorem waste_eq (c : Universe A L p Λ P G₁ G₀ D) (h₀ : a₀ ∈ A) (home : ∀ k, a k ∈ A) (h : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2) (v0 : 0 < v) (hv : v = 6 * p * s) (hs : Λ = 9 * p * s ^ 2) (X : (I ⊕ K → ℝ) → ℝ) {g : (I → ℝ) → ℂ} (sg : ContDiff ℝ 2 g) (t : ℝ) (y : I ⊕ K → ℝ) :
    waste a P (whole A Λ G₁ G₀ D m X) (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) (v • up A) g (tone m v) t y =
      Complex.I * ∑ i, ∑ j, (rise i (P i j) (low y) * way a j (ship g (v • up A) (tone m v) t) y + P i j (low y) * way a i (way a j (ship g (v • up A) (tone m v) t)) y)
      + ∑ i, -((rise i (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i) (low y) : ℂ) * ship g (v • up A) (tone m v) t y)
      + ∑ i, -(((2 * drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i (low y) + (v • up A) i : ℝ) : ℂ) * way a i (ship g (v • up A) (tone m v) t) y)
      + Complex.I * (((D (low y) : ℝ) : ℂ) + ((-(1 / v ^ 2) * ∑ i, rise i (tail G₁ (fun x => G₀ x + hum m v) a₀) (low y) * ∑ j, P i j (low y) * rise j (tail G₁ (fun x => G₀ x + hum m v) a₀) (low y) : ℝ) : ℂ)) * ship g (v • up A) (tone m v) t y
      + Complex.I * X y * ship g (v • up A) (tone m v) t y + ∑ k, rim g (v • up A) (tone m v) v k t y := by
  have b := (c.more (hum m v)).balance h₀ v0 hv hs (low y)
  have e := along a home sg (tone m v) t y (v := v)
  have r : ∑ k, rim g (v • up A) (tone m v) v k t y = ∑ k, 3 / 2 * v * (y (Sum.inr k) * slope (Sum.inr k) (ship g (v • up A) (tone m v) t) y + ship g (v • up A) (tone m v) t y / 2) - Complex.I / 2 * ∑ k, slope (Sum.inr k) (slope (Sum.inr k) (ship g (v • up A) (tone m v) t)) y
      + Complex.I / 2 * (∑ k, (m k : ℂ) ^ 2 * y (Sum.inr k) ^ 2) * ship g (v • up A) (tone m v) t y - Complex.I / 2 * (∑ k, (pitch m v k : ℂ)) * ship g (v • up A) (tone m v) t y + widens g (v • up A) (tone m v) t y := by
    unfold widens
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (still h g (v • up A) t k y).symm
  have w : whole A Λ G₁ G₀ D m X y - ∑ i, rise i (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) (low y) * drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i (low y) = D (low y) + (-(1 / v ^ 2) * ∑ i, rise i (tail G₁ (fun x => G₀ x + hum m v) a₀) (low y) * ∑ j, P i j (low y) * rise j (tail G₁ (fun x => G₀ x + hum m v) a₀) (low y)) - hum m v + 1 / 2 * ∑ k, m k ^ 2 * y (Sum.inr k) ^ 2 + X y := by
    have x : Hubble.energy A Λ G₁ (fun x => G₀ x + hum m v) D (low y) = Hubble.energy A Λ G₁ G₀ D (low y) + hum m v := by unfold Hubble.energy; ring
    rw [x] at b
    unfold whole; linarith
  have q : ∑ i, -(((2 * drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i (low y) + (v • up A) i : ℝ) : ℂ) * way a i (ship g (v • up A) (tone m v) t) y) = -(2 * ∑ i, (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i (low y) : ℂ) * way a i (ship g (v • up A) (tone m v) t) y) - ∑ i, ((v • up A) i : ℂ) * way a i (ship g (v • up A) (tone m v) t) y := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [q, e, r, Finset.sum_neg_distrib]
  unfold waste
  rw [w]
  generalize ∑ i, ∑ j, ((rise i (P i j) (low y) : ℂ) * way a j (ship g (v • up A) (tone m v) t) y + P i j (low y) * way a i (way a j (ship g (v • up A) (tone m v) t)) y) = T
  generalize ∑ i, (rise i (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i) (low y) : ℂ) * ship g (v • up A) (tone m v) t y = R
  generalize ∑ i, (drive P (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) i (low y) : ℂ) * way a i (ship g (v • up A) (tone m v) t) y = Q
  generalize (-(1 / v ^ 2) * ∑ i, rise i (tail G₁ (fun x => G₀ x + hum m v) a₀) (low y) * ∑ j, P i j (low y) * rise j (tail G₁ (fun x => G₀ x + hum m v) a₀) (low y)) = B
  unfold hum
  push_cast
  linear_combination (R + 2 * Q) * Complex.I_sq

variable {r : ℝ}

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem fast_neg {F : ℝ → (I ⊕ K → ℝ) → ℂ} {d : I → ℝ} (h : Fast r d F) : Fast r d fun t y => -F t y := by
  have := (Slow.const (r := r) (d := d) (I := I) (K := K) (-1)).mul_fast h
  simpa only [neg_one_mul] using this

/-- **All that is left dies out faster than every power of the time.** -/
theorem waste_fast (c : Universe A L p Λ P G₁ G₀ D) (h₀ : a₀ ∈ A) (home : ∀ k, a k ∈ A) (h : ∀ k, (3 / 2 * v) ^ 2 < m k ^ 2) (v0 : 0 < v) (hv : v = 6 * p * s) (hs : Λ = 9 * p * s ^ 2) {X : (I ⊕ K → ℝ) → ℝ} (hX : Fast r (v • up A) fun _ (y : I ⊕ K → ℝ) => (X y : ℂ)) {n : ℝ} (n0 : n < 0) (hD : Grows D (up A) n)
    {g : (I → ℝ) → ℂ} (sg : ContDiff ℝ 2 g) (cg : HasCompactSupport g) :
    Fast r (v • up A) (waste a P (whole A Λ G₁ G₀ D m X) (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) (v • up A) g (tone m v)) := by
  rw [show waste a P (whole A Λ G₁ G₀ D m X) (Hubble.wave A G₁ (fun x => G₀ x + hum m v) a₀ s v) (v • up A) g (tone m v) = _ from funext fun t => funext fun y => waste_eq a c h₀ home h v0 hv hs X sg t y]
  have c' := c.more (hum m v)
  have pos := tone_pos h
  have st : ContDiff ℝ 2 (table (K := K)) := table_smooth
  have m0 : Mild r (v • up A) 2 (ship (K := K) g (v • up A) (tone m v)) := (part_mild 2 sg cg).mul ((cut_mild 2 st table_out).mul (bell_mild pos 2))
  have m1 : ∀ i, Mild r (v • up A) 1 fun t => way a i (ship g (v • up A) (tone m v) t) := m0.way a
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
    have u := Slow.mul_fast (((Slow.const (3 / 2 * v + Complex.I * tone m v k)).mul inv).add ((Slow.const (-1)).mul i2)) ((Slow.field k).mul_fast e₁)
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
