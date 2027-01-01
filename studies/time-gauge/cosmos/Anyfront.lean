import Anytime

/- **The packet times some distances, put into the equation without time.**

`Anypart.front` is a product of distances from the history, each measured in widths of the packet. Here are its slopes (`front_slope`) and what one gets if the packet times such a product is put into the equation turned around (`turn_front`).

**What is proved.** The first part is the product times what the packet alone gives. In all other parts one or two of the distances are gone, and each of these parts has at least one factor `1 / √K`. This is exact. -/
namespace Anyfront
open MeasureTheory Set Topology Function Manyheavy Movingwave Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The first slope of a product of distances: one of them is gone. -/
noncomputable def front₁ (K : ℝ) (l : List ι) (i : ι) (x : ι → ℝ) : ℝ := √K * ∑ k : Fin l.length, along i (l.get k) * front K (l.eraseIdx k) x
/-- The second slope: two of them are gone. -/
noncomputable def front₂ (K : ℝ) (l : List ι) (i j : ι) (x : ι → ℝ) : ℝ := √K * ∑ k : Fin l.length, along i (l.get k) * front₁ K (l.eraseIdx k) j x

omit [Fintype ι] in
theorem front₁_cont (K : ℝ) (l : List ι) (i : ι) : Continuous (front₁ K l i) := by
  unfold front₁
  exact continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_const.mul (front_cont K _))

omit [Fintype ι] in
theorem front₂_cont (K : ℝ) (l : List ι) (i j : ι) : Continuous (front₂ K l i j) := by
  unfold front₂
  exact continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_const.mul (front₁_cont K _ j))

omit [Fintype ι] in
/-- **The slope of a product of distances.** -/
theorem front_slope (K : ℝ) (j : ι) : ∀ l : List ι, Slope (along j) (front K l) (front₁ K l j)
  | [] => fun q => by
    have e : front K ([] : List ι) = fun _ => (1 : ℝ) := funext fun x => front_nil K x
    rw [e, front₁]
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | i :: l => fun q => by
    have h := front_slope K j l q
    have a : HasDerivAt (fun t : ℝ => √K * (q + t • along j) i) (√K * along j i) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (along j i)).const_add (q i)).const_mul √K
      simpa using this
    have e : front K (i :: l) = fun x => √K * x i * front K l x := funext fun x => front_cons K i l x
    rw [e]
    refine (a.mul h).congr_deriv ?_
    simp only [zero_smul, add_zero]
    have s : front₁ K (i :: l) j q = √K * (along j i * front K l q + ∑ k : Fin l.length, along j (l.get k) * (√K * q i * front K (l.eraseIdx k) q)) := by
      rw [front₁]
      congr 1
      refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
      congr 1
    rw [s, front₁, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype ι] in
theorem front_slope₂ (K : ℝ) (l : List ι) (i j : ι) : Slope (along j) (front₁ K l i) (front₂ K l i j) := fun q => by
  unfold front₁ front₂
  exact (HasDerivAt.fun_sum fun (k : Fin l.length) _ => ((front_slope K j (l.eraseIdx k)) q).const_mul (along i (l.get k))).const_mul √K

omit [Fintype ι] [DecidableEq ι] in
/-- The same with the distance from a place `z`, as a complex number. -/
theorem slope_from {e : ι → ℝ} {f f' : (ι → ℝ) → ℝ} (h : Slope e f f') (z : ι → ℝ) : Slope e (fun q => (f (q - z) : ℂ)) fun q => (f' (q - z) : ℂ) := fun q => by
  have := (h (q - z)).ofReal_comp
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [sub_add_eq_add_sub]

omit [Fintype ι] in
/-- **A wave that one can look with, times something smooth.** -/
theorem times {k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) {φ : (ι → ℝ) → ℂ} {φ₁ : ι → (ι → ℝ) → ℂ} {φ₂ : ι → ι → (ι → ℝ) → ℂ}
    (c : Continuous φ) (c₁ : ∀ i, Continuous (φ₁ i)) (c₂ : ∀ i j, Continuous (φ₂ i j)) (s : ∀ i, Slope (along i) φ (φ₁ i)) (s₁ : ∀ i j, Slope (along j) (φ₁ i) (φ₂ i j)) :
    Test k (fun q => φ q * f q) (fun i q => φ₁ i q * f q + φ q * f₁ i q) (fun i j q => (φ₂ i j q * f q + φ₁ i q * f₁ j q) + (φ₁ j q * f₁ i q + φ q * f₂ i j q)) where
  cont := c.mul t.cont
  cont₁ i := ((c₁ i).mul t.cont).add (c.mul (t.cont₁ i))
  cont₂ i j := (((c₂ i j).mul t.cont).add ((c₁ i).mul (t.cont₁ j))).add (((c₁ j).mul (t.cont₁ i)).add (c.mul (t.cont₂ i j)))
  zero q hq := by rw [t.zero q hq, mul_zero]
  zero₁ i q hq := by rw [t.zero q hq, t.zero₁ i q hq, mul_zero, mul_zero, add_zero]
  zero₂ i j q hq := by simp [t.zero q hq, t.zero₁ i q hq, t.zero₁ j q hq, t.zero₂ i j q hq]
  slope i q := by
    have := (s i q).mul (t.slope i q)
    simpa only [zero_smul, add_zero] using this
  slope₁ i j q := by
    have := ((s₁ i j q).mul (t.slope j q)).add ((s j q).mul (t.slope₁ i j q))
    simpa only [zero_smul, add_zero] using this

omit [DecidableEq ι] in
/-- **The equation turned around, for a product.** The parts with slopes of the factor `φ` stand apart. -/
theorem turn_times (L : Law ι W) (K : ℝ) (q : ι → ℝ) (even : ∀ i j, L.metric q i j = L.metric q j i) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) (φ : (ι → ℝ) → ℂ) (φ₁ : ι → (ι → ℝ) → ℂ) (φ₂ : ι → ι → (ι → ℝ) → ℂ) :
    turn L K (fun q => φ q * f q) (fun i q => φ₁ i q * f q + φ q * f₁ i q) (fun i j q => (φ₂ i j q * f q + φ₁ i q * f₁ j q) + (φ₁ j q * f₁ i q + φ q * f₂ i j q)) q
      = φ q * turn L K f f₁ f₂ q + ∑ i, φ₁ i q * (2 * (K : ℂ)⁻¹ ^ 2 * ∑ j, (L.metric q i j : ℂ) * f₁ j q + (K : ℂ)⁻¹ ^ 2 * L.first q i * f q - 2 * Complex.I * (K : ℂ)⁻¹ * L.shift q i * f q)
        + (K : ℂ)⁻¹ ^ 2 * ∑ i, ∑ j, φ₂ i j q * (L.metric q i j * f q) := by
  have sw : ∑ i, ∑ j, (L.metric q i j : ℂ) * (φ₁ j q * f₁ i q) = ∑ i, ∑ j, (L.metric q i j : ℂ) * (φ₁ i q * f₁ j q) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [even j i]
  have a : ∑ i, ∑ j, (L.metric q i j : ℂ) * ((φ₂ i j q * f q + φ₁ i q * f₁ j q) + (φ₁ j q * f₁ i q + φ q * f₂ i j q)) = ∑ i, ∑ j, φ₂ i j q * (L.metric q i j * f q) + 2 * ∑ i, ∑ j, (L.metric q i j : ℂ) * (φ₁ i q * f₁ j q) + φ q * ∑ i, ∑ j, (L.metric q i j : ℂ) * f₂ i j q := by
    rw [two_mul]
    nth_rewrite 2 [← sw]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have b : ∑ i, φ₁ i q * (2 * (K : ℂ)⁻¹ ^ 2 * ∑ j, (L.metric q i j : ℂ) * f₁ j q + (K : ℂ)⁻¹ ^ 2 * L.first q i * f q - 2 * Complex.I * (K : ℂ)⁻¹ * L.shift q i * f q)
      = (K : ℂ)⁻¹ ^ 2 * (2 * ∑ i, ∑ j, (L.metric q i j : ℂ) * (φ₁ i q * f₁ j q)) + (K : ℂ)⁻¹ ^ 2 * ((∑ i, (L.first q i : ℂ) * φ₁ i q) * f q) - 2 * Complex.I * (K : ℂ)⁻¹ * ((∑ i, (L.shift q i : ℂ) * φ₁ i q) * f q) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    · ring
  have d : ∑ i, (L.first q i : ℂ) * (φ₁ i q * f q + φ q * f₁ i q) = (∑ i, (L.first q i : ℂ) * φ₁ i q) * f q + φ q * ∑ i, (L.first q i : ℂ) * f₁ i q := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : ∑ i, (L.shift q i : ℂ) * (φ₁ i q * f q + φ q * f₁ i q) = (∑ i, (L.shift q i : ℂ) * φ₁ i q) * f q + φ q * ∑ i, (L.shift q i : ℂ) * f₁ i q := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [turn, turn, a, b, d, e]
  ring

/-- In a sum over the directions the slope of a product of distances picks those that stand in it. -/
theorem pick (K : ℝ) (l : List ι) (x : ι → ℝ) (Y : ι → ℂ) : ∑ i, (front₁ K l i x : ℂ) * Y i = √K * ∑ k : Fin l.length, (front K (l.eraseIdx k) x : ℂ) * Y (l.get k) := by
  have one : ∀ k : Fin l.length, ∑ i, (along i (l.get k) : ℂ) * Y i = Y (l.get k) := fun k => by
    rw [Finset.sum_eq_single (l.get k) (fun i _ hi => by rw [along_other hi.symm]; simp) fun h => absurd (Finset.mem_univ _) h, along_self]
    simp
  have a : ∀ i, (front₁ K l i x : ℂ) * Y i = √K * ∑ k : Fin l.length, (front K (l.eraseIdx k) x : ℂ) * ((along i (l.get k) : ℂ) * Y i) := fun i => by
    rw [front₁]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [a]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, one]

theorem pick₂ (K : ℝ) (K0 : 0 ≤ K) (l : List ι) (x : ι → ℝ) (Y : ι → ι → ℂ) :
    ∑ i, ∑ j, (front₂ K l i j x : ℂ) * Y i j = K * ∑ k : Fin l.length, ∑ k' : Fin (l.eraseIdx k).length, (front K ((l.eraseIdx k).eraseIdx k') x : ℂ) * Y (l.get k) ((l.eraseIdx k).get k') := by
  have one : ∀ (k : Fin l.length) (f : ι → ℂ), ∑ i, (along i (l.get k) : ℂ) * f i = f (l.get k) := fun k f => by
    rw [Finset.sum_eq_single (l.get k) (fun i _ hi => by rw [along_other hi.symm]; simp) fun h => absurd (Finset.mem_univ _) h, along_self]
    simp
  have a : ∀ i, ∑ j, (front₂ K l i j x : ℂ) * Y i j = √K * ∑ k : Fin l.length, (along i (l.get k) : ℂ) * ∑ j, (front₁ K (l.eraseIdx k) j x : ℂ) * Y i j := fun i => by
    simp only [front₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [a]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [one, pick]
  have sq : (K : ℂ) = √K * √K := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt K0]
  rw [sq, mul_assoc, ← Finset.mul_sum]

/-- How a distance changes along a history, at a distance from it: the speed there. -/
noncomputable def drift (L : Law ι W) (i : ι) (z : Now ι × (ι → ℝ)) : ℂ := ∑ j, (L.metric (z.1.1 + z.2) i j : ℂ) * pace z.1.2.1 z.1.2.2 z.2 j + L.shift (z.1.1 + z.2) i

/-- What the slope of the cut adds to the slope of a distance. -/
noncomputable def lap (L : Law ι W) (R : ℝ) (i : ι) (q x : ι → ℝ) : ℂ := 4 * (cut₁ R (far x) : ℂ) * ∑ j, (L.metric q i j : ℂ) * x j

/-- **The packet times some distances, in the equation turned around.** -/
theorem turn_front {L : Law ι W} (even : ∀ q i j, L.metric q i j = L.metric q j i) {K : ℝ} (K0 : 0 < K) (R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) (N : ι → ι → ℂ) (z : ι → ℝ) (l : List ι) (q : ι → ℝ) :
    turn L K (fun q => (front K l (q - z) : ℂ) * wave K R c A p N (q - z)) (fun i q => (front₁ K l i (q - z) : ℂ) * wave K R c A p N (q - z) + (front K l (q - z) : ℂ) * wave₁ K R c A p N i (q - z))
      (fun i j q => ((front₂ K l i j (q - z) : ℂ) * wave K R c A p N (q - z) + (front₁ K l i (q - z) : ℂ) * wave₁ K R c A p N j (q - z)) + ((front₁ K l j (q - z) : ℂ) * wave₁ K R c A p N i (q - z) + (front K l (q - z) : ℂ) * mixed K R c A p N i j (q - z))) q
      = (front K l (q - z) : ℂ) * (wave K R c A p N (q - z) * (-symbol L q (pace p N (q - z)) - Complex.I * (K : ℂ)⁻¹ * trace L q (pace p N (q - z)) N + (K : ℂ)⁻¹ ^ 2 * L.tail q)
          + c * (Complex.exp (-(Complex.I * K * phase A p N (q - z))) * ((K : ℂ)⁻¹ * brim L K⁻¹ R q p N (q - z))))
        + √K * ∑ k : Fin l.length, (front K (l.eraseIdx k) (q - z) : ℂ) * (wave K R c A p N (q - z) * (-(2 * Complex.I * (K : ℂ)⁻¹) * (∑ j, (L.metric q (l.get k) j : ℂ) * pace p N (q - z) j + L.shift q (l.get k)) + (K : ℂ)⁻¹ ^ 2 * L.first q (l.get k))
          + c * (Complex.exp (-(Complex.I * K * phase A p N (q - z))) * ((K : ℂ)⁻¹ ^ 2 * lap L R (l.get k) q (q - z))))
        + (K : ℂ)⁻¹ * ∑ k : Fin l.length, ∑ k' : Fin (l.eraseIdx k).length, (front K ((l.eraseIdx k).eraseIdx k') (q - z) : ℂ) * (L.metric q (l.get k) ((l.eraseIdx k).get k') * wave K R c A p N (q - z)) := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  rw [turn_times L K q (even q) (fun q => wave K R c A p N (q - z)) (fun i q => wave₁ K R c A p N i (q - z)) (fun i j q => mixed K R c A p N i j (q - z)) (fun q => (front K l (q - z) : ℂ)) (fun i q => (front₁ K l i (q - z) : ℂ)) (fun i j q => (front₂ K l i j (q - z) : ℂ)),
    turn_wave L K0.ne' R c A p N z q, pick, pick₂ K K0.le]
  have slope : ∀ i, 2 * (K : ℂ)⁻¹ ^ 2 * ∑ j, (L.metric q i j : ℂ) * wave₁ K R c A p N j (q - z) + (K : ℂ)⁻¹ ^ 2 * L.first q i * wave K R c A p N (q - z) - 2 * Complex.I * (K : ℂ)⁻¹ * L.shift q i * wave K R c A p N (q - z)
      = wave K R c A p N (q - z) * (-(2 * Complex.I * (K : ℂ)⁻¹) * (∑ j, (L.metric q i j : ℂ) * pace p N (q - z) j + L.shift q i) + (K : ℂ)⁻¹ ^ 2 * L.first q i)
          + c * (Complex.exp (-(Complex.I * K * phase A p N (q - z))) * ((K : ℂ)⁻¹ ^ 2 * lap L R i q (q - z))) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (-(Complex.I * K * phase A p N (q - z))) := ⟨_, rfl⟩
    have w : ∀ j, wave₁ K R c A p N j (q - z) = -(Complex.I * K) * (wave K R c A p N (q - z) * pace p N (q - z) j) + c * (E * (2 * (cut₁ R (far (q - z)) : ℂ) * (q - z) j)) := fun j => by
      rw [wave₁, side, wave, ← hE, pace]
      push_cast
      ring
    have s : ∑ j, (L.metric q i j : ℂ) * wave₁ K R c A p N j (q - z) = -(Complex.I * K) * (wave K R c A p N (q - z) * ∑ j, (L.metric q i j : ℂ) * pace p N (q - z) j) + c * (E * (2 * (cut₁ R (far (q - z)) : ℂ) * ∑ j, (L.metric q i j : ℂ) * (q - z) j)) := by
      simp only [w, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [s, lap, ← hE]
    obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = (K : ℂ)⁻¹ := ⟨_, rfl⟩
    have Kκ : (K : ℂ) * κ = 1 := by rw [hκ, mul_inv_cancel₀ K1]
    rw [← hκ]
    linear_combination (-(2 * Complex.I * κ) * (wave K R c A p N (q - z) * ∑ j, (L.metric q i j : ℂ) * pace p N (q - z) j)) * Kκ
  simp only [slope]
  congr 1
  rw [← mul_assoc]
  congr 1
  field_simp

#print axioms front₁_cont
#print axioms front₂_cont
#print axioms front_slope
#print axioms front_slope₂
#print axioms slope_from
#print axioms times
#print axioms turn_times
#print axioms pick
#print axioms pick₂
#print axioms turn_front
end Anyfront
