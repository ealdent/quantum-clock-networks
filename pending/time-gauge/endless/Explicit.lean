import Exactly

/- Our universe with infinitely many gravitational waves: q = 1, r = 2/3, c = 4/9 and
   s the square root of the volume. Each wave has the state that a quantum field has in an
   expansion driven by the energy of empty space. -/
namespace Explicit
open Filter Topology Complex Quiet Crowd Entry Ahead Matter Endless Sea Exactly

/-- The bell curve of a wave with wave number k l at the size s. Here a = s^(2/3) is the
    length by which space has grown. -/
noncomputable def curve (k l s : ℝ) : ℂ := ((3 / 2 * k * l ^ 2 : ℝ) : ℂ) * (I * ((s ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ 2 / (((s ^ (2 / 3 : ℝ) : ℝ) : ℂ) + I * l))

theorem below {a l : ℝ} (a0 : 0 < a) : ((a : ℝ) : ℂ) + I * l ≠ 0 := fun h => by
  have := congrArg re h
  simp at this
  exact a0.ne' this

theorem curve_is {k l s : ℝ} (s0 : 0 < s) : curve k l s = ((3 / 2 * k * l ^ 2 * (s ^ (2 / 3 : ℝ)) ^ 2 / ((s ^ (2 / 3 : ℝ)) ^ 2 + l ^ 2) : ℝ) : ℂ) * (l + ((s ^ (2 / 3 : ℝ) : ℝ) : ℂ) * I) := by
  have a0 : 0 < s ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos s0 _
  set a := s ^ (2 / 3 : ℝ) with ha
  have n := below (l := l) a0
  have d : ((a : ℂ)) ^ 2 + (l : ℂ) ^ 2 ≠ 0 := by
    have : a ^ 2 + l ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have key : I * (a : ℂ) ^ 2 / (a + I * l) = (a : ℂ) ^ 2 * (l + a * I) / ((a : ℂ) ^ 2 + (l : ℂ) ^ 2) := by
    rw [div_eq_div_iff n d]
    linear_combination (-(a ^ 3 * l) : ℂ) * I_sq
  rw [curve, ← ha, key]
  push_cast
  ring

theorem curve_re {k l s : ℝ} (s0 : 0 < s) : (curve k l s).re = 3 / 2 * k * l ^ 3 * (s ^ (2 / 3 : ℝ)) ^ 2 / ((s ^ (2 / 3 : ℝ)) ^ 2 + l ^ 2) := by
  rw [curve_is s0, re_ofReal_mul]
  simp
  ring

theorem curve_norm {k l s : ℝ} (s0 : 0 < s) : ‖curve k l s‖ ^ 2 = (3 / 2 * k * l ^ 2) ^ 2 * (s ^ (2 / 3 : ℝ)) ^ 4 / ((s ^ (2 / 3 : ℝ)) ^ 2 + l ^ 2) := by
  have a0 : 0 < s ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos s0 _
  rw [curve_is s0, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, ← normSq_eq_norm_sq, normSq_add_mul_I]
  field_simp
  ring

/-- **It obeys the equation of a quantum field in this expansion.** -/
theorem curve_moves {k l s : ℝ} (k0 : 0 < k) (s0 : 0 < s) :
    HasDerivAt (curve k l) (I * ((k * s ^ (1 : ℝ) : ℝ) : ℂ) * lam (4 / 9 / k ^ 2 * s ^ (-2 * (1 : ℝ) - 2)) (1 / k ^ 2 * s ^ ((2 / 3 : ℝ) - 2 * 1) * (k * l) ^ 2) (curve k l s)) s := by
  have a0 : 0 < s ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos s0 _
  have da := (Exact.power (2 / 3 : ℝ) s0).ofReal_comp
  have n := below (l := l) a0
  have d := (((da.pow 2).const_mul I).div (da.add_const (I * (l : ℂ))) n).const_mul ((3 / 2 * k * l ^ 2 : ℝ) : ℂ)
  refine d.congr_deriv ?_
  have kc : (k : ℂ) ≠ 0 := by exact_mod_cast k0.ne'
  have ac : ((s ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast a0.ne'
  have cube : s ^ 2 = (s ^ (2 / 3 : ℝ)) ^ 3 := by rw [← Real.rpow_natCast (s ^ (2 / 3 : ℝ)), ← Real.rpow_mul s0.le]; norm_num
  have e1 : s ^ (2 / 3 - 1 : ℝ) = s / (s ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [Real.rpow_sub s0, Real.rpow_one, div_eq_div_iff s0.ne' (by positivity), ← pow_succ', ← cube, pow_two]
  have e2 : s ^ (-2 * (1 : ℝ) - 2) = 1 / (s ^ (2 / 3 : ℝ)) ^ 6 := by
    rw [show (s ^ (2 / 3 : ℝ)) ^ 6 = ((s ^ (2 / 3 : ℝ)) ^ 3) ^ 2 by ring, ← cube, show -2 * (1 : ℝ) - 2 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg s0.le, Real.rpow_natCast, one_div]; ring
  have e3 : s ^ ((2 / 3 : ℝ) - 2 * 1) = 1 / (s ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [Real.rpow_sub s0, mul_one, Real.rpow_two, div_eq_div_iff (by positivity) (by positivity), cube]; ring
  rw [lam, curve, e1, e2, e3, Real.rpow_one]
  simp only [Pi.pow_apply]
  generalize s ^ (2 / 3 : ℝ) = a at *
  push_cast
  have i2 : I ^ 2 = -1 := I_sq
  generalize hu : (a : ℂ) + I * l = u at n
  field_simp
  simp only [i2]
  rw [← hu]
  ring_nf
  simp only [i2]
  ring

/-- **Our universe with infinitely many gravitational waves.** Wave j has the wave
    number k l_j and enters at the size S_j. -/
noncomputable def sky (k : ℝ) (k0 : 0 < k) (l S : ℕ → ℝ) (l0 : ∀ j, 0 < l j) (one : 1 ≤ S 0) (mono : Monotone S) : Sky where
  k := k
  q := 1
  r := 2 / 3
  c := 4 / 9
  κ j := k * l j
  S := S
  z j s := curve k (l j) (max s (S j))
  k0 := k0
  r0 := by norm_num
  c0 := by norm_num
  fast := by norm_num
  one := one
  mono := mono
  z0 j s hs := by
    have s0 : 0 < s := by linarith [mono (Nat.zero_le j)]
    have a0 : 0 < s ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos s0 _
    have := l0 j
    rw [max_eq_left hs, curve_re s0]; positivity
  before j s hs := by simp only [max_eq_right hs, max_self]
  cont j s hs := by
    have s0 : 0 < s := by linarith [mono (Nat.zero_le j), Set.mem_Ici.mp hs]
    have c : ContinuousWithinAt (curve k (l j)) (Set.Ici (S j)) s := (curve_moves k0 s0).continuousAt.continuousWithinAt
    exact c.congr (fun t ht => by rw [max_eq_left (Set.mem_Ici.mp ht)]) (by rw [max_eq_left (Set.mem_Ici.mp hs)])
  moves j s hs := by
    have s0 : 0 < s := by linarith [mono (Nat.zero_le j)]
    have ev : (fun s => curve k (l j) (max s (S j))) =ᶠ[𝓝 s] curve k (l j) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using by rw [max_eq_left (le_of_lt ht)]
    refine (HasDerivAt.congr_of_eventuallyEq (curve_moves k0 s0) ev).congr_deriv ?_
    simp only [max_eq_left hs.le]

variable {k : ℝ} {k0 : 0 < k} {l S : ℕ → ℝ} {l0 : ∀ j, 0 < l j} {one : 1 ≤ S 0} {mono : Monotone S}

/-- **The share of a wave in the energy when it enters.** Here X is 2π times the Hubble length, divided
    by the wavelength at the entry, and S² is the volume at the entry. -/
theorem first_is (j : ℕ) {X : ℝ} (hX : l j = X * S j ^ (2 / 3 : ℝ)) : (sky k k0 l S l0 one mono).first j = (1 + 2 * X ^ 2) / (3 * k * X) * (S j ^ 2)⁻¹ := by
  have s0 : 0 < S j := by linarith [mono (Nat.zero_le j)]
  have a0 : 0 < S j ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos s0 _
  have X0 : 0 < X := by
    have := l0 j
    rw [hX] at this
    exact (pos_iff_pos_of_mul_pos this).mpr a0
  have cube : S j ^ 2 = (S j ^ (2 / 3 : ℝ)) ^ 3 := by rw [← Real.rpow_natCast (S j ^ (2 / 3 : ℝ)), ← Real.rpow_mul s0.le]; norm_num
  have e2 : S j ^ (-2 * (1 : ℝ) - 2) = 1 / (S j ^ (2 / 3 : ℝ)) ^ 6 := by
    rw [show (S j ^ (2 / 3 : ℝ)) ^ 6 = ((S j ^ (2 / 3 : ℝ)) ^ 3) ^ 2 by ring, ← cube, show -2 * (1 : ℝ) - 2 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg s0.le, Real.rpow_natCast, one_div]; ring
  have e3 : S j ^ ((2 / 3 : ℝ) - 2 * 1) = 1 / (S j ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [Real.rpow_sub s0, mul_one, Real.rpow_two, div_eq_div_iff (by positivity) (by positivity), cube]; ring
  simp only [Sky.first, Sky.part, Sky.b₁, Sky.β, Sky.b₂, sky, share, mean, max_self]
  rw [curve_re s0, curve_norm s0, e2, e3, cube, hX]
  generalize S j ^ (2 / 3 : ℝ) = a at *
  have : a ^ 2 + (X * a) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Our universe: exact time with infinitely many waves.** Let the waves enter at one
    wavelength or at any others, so that their shares (1 + 2X²)/(3kX) · 1/volume add up to a finite number.
    Then the matter of every solution has the exact time log(s)/(2k). -/
theorem ours {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {h p : ℕ → Module.End ℂ F} {H C : F →L[ℂ] F} {x y : ℝ → F} {o : ℕ} {X : ℕ → ℝ}
    (hX : ∀ j, l j = X j * S j ^ (2 / 3 : ℝ)) (st : ∀ N, Stage h p H N) (so : ∀ N, Solves (sky k k0 l S l0 one mono) h p H o N x y fun _ => 0) (ho : S o = S 0) (hC : ∀ N, Of h p N C)
    (fin : Summable fun j => (1 + 2 * X j ^ 2) / (3 * k * X j) * (S j ^ 2)⁻¹) (light : ∑' j, (1 + 2 * X j ^ 2) / (3 * k * X j) * (S j ^ 2)⁻¹ + ‖H‖ / (k * S 0) ^ 2 ≤ 1 / 2)
    (all : Tendsto S atTop atTop) {ν : ℝ} (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ L, Tendsto (fun s => exp (-(σ * I * ν * ((Real.log s / (2 * k) : ℝ) : ℂ))) *
      (Regardless.energy C H (sky k k0 l S l0 one mono).b₃ (Spent.sea (sky k k0 l S l0 one mono) h p C x) x y s + σ * I * Regardless.weight C x y s)) atTop (𝓝 L) := by
  have f : (sky k k0 l S l0 one mono).first = fun j => (1 + 2 * X j ^ 2) / (3 * k * X j) * (S j ^ 2)⁻¹ := funext fun j => first_is j (hX j)
  have t : ∀ s, time (sky k k0 l S l0 one mono) s = Real.log s / (2 * k) := fun s => if_pos rfl
  have S0 : 0 < S 0 := by linarith
  have b : (sky k k0 l S l0 one mono).b₃ (S 0) * ‖H‖ = ‖H‖ / (k * S 0) ^ 2 := by
    simp only [Sky.b₃, sky]
    rw [show -2 * (1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg S0.le, Real.rpow_natCast]
    field_simp
  have := exactly st so ho hC (le_refl (1 : ℝ)) (by rw [f]; exact fin) (by rw [f]; exact (add_le_add le_rfl b.le).trans light) all e hσ
  simpa only [t] using this

/-- If all waves enter at one wavelength, the two sums of the distance theorem are finite when the sum of 1/volume is. -/
theorem sums {X : ℝ} (hX : ∀ j, l j = X * S j ^ (2 / 3 : ℝ)) (fin : Summable fun j => (S j ^ 2)⁻¹) :
    Summable (sky k k0 l S l0 one mono).first ∧ Summable fun j => (sky k k0 l S l0 one mono).first j ^ 2 * (sky k k0 l S l0 one mono).S j ^ ((sky k k0 l S l0 one mono).q + 1) := by
  have f := fun j => first_is (k := k) (k0 := k0) (l := l) (S := S) (l0 := l0) (one := one) (mono := mono) j (hX j)
  constructor
  · rw [funext f]; exact fin.mul_left _
  · refine (fin.mul_left (((1 + 2 * X ^ 2) / (3 * k * X)) ^ 2)).congr fun j => ?_
    have s0 : 0 < S j := by linarith [mono (Nat.zero_le j)]
    rw [f]
    show _ = _ * S j ^ ((1 : ℝ) + 1)
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp

#print axioms curve_moves
#print axioms first_is
#print axioms sums
#print axioms ours
end Explicit
