import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- **In a state with one exact energy the number of quanta is nearly sharp.** One wave of light with the frequency `f` acts on matter with the bounded energy `h`. The matter acts on the wave by the operator `A`, with the true strength of light and no largest number of quanta. `φ n` is the state of the matter that belongs to `n` quanta, and `Still` is the equation "energy times state = `E` times state". If the matter has a bounded energy and the force of the light has a bounded strength, then `n` can only differ from `E / f` by a few quanta: `φ n` falls off faster than every power of the distance from `E / f` (`near_number`). The bound does not depend on the number of quanta. -/
namespace Nearnumber
open ContinuousLinearMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The equation without time for matter and one wave.** The state `φ` has the length one. For every number `n` of quanta the energies of the wave, of the matter and of the interaction add up to `E`. -/
structure Still (f : ℝ) (h A : W →L[ℂ] W) (E : ℝ) (φ : ℕ → W) : Prop where
  one : HasSum (fun n => ‖φ n‖ ^ 2) 1
  rule : ∀ n : ℕ, ((E - f * n : ℝ) : ℂ) • φ n - h (φ n) = (√(n : ℝ) : ℂ) • A (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1))

/-- One more than the distance of `n` from `N`. -/
noncomputable def away (N : ℝ) (n : ℕ) : ℝ := 1 + |(n : ℝ) - N|

theorem away_one (N : ℝ) (n : ℕ) : 1 ≤ away N n := le_add_of_nonneg_right (abs_nonneg _)

theorem away_next (N : ℝ) (n : ℕ) : away N n ≤ 4 * away N (n + 1) ∧ away N n ≤ 4 * away N (n - 1) ∧ away N (n + 1) ≤ 4 * away N n := by
  have a := away_one N n
  have b := away_one N (n + 1)
  have c := away_one N (n - 1)
  have e : |(n : ℝ) - ((n - 1 : ℕ) : ℝ)| ≤ 1 := by
    rcases n with _ | n
    · simp
    · simp
  have t := abs_sub_abs_le_abs_sub ((n : ℝ) - N) (((n - 1 : ℕ) : ℝ) - N)
  have u := abs_sub_abs_le_abs_sub ((n : ℝ) - N) (((n + 1 : ℕ) : ℝ) - N)
  have v := abs_sub_abs_le_abs_sub (((n + 1 : ℕ) : ℝ) - N) ((n : ℝ) - N)
  have p : |(n : ℝ) - N - (((n + 1 : ℕ) : ℝ) - N)| = 1 := by push_cast; rw [show (n : ℝ) - N - (n + 1 - N) = -1 by ring]; norm_num
  rw [show (n : ℝ) - N - (((n - 1 : ℕ) : ℝ) - N) = n - ((n - 1 : ℕ) : ℝ) by ring] at t
  rw [p] at u
  rw [abs_sub_comm (((n + 1 : ℕ) : ℝ) - N) ((n : ℝ) - N), p] at v
  unfold away at *
  exact ⟨by linarith, by linarith, by linarith⟩

theorem root_next {N : ℝ} {n m : ℕ} (le : away N n ≤ 4 * away N m) : √(away N n) ≤ 2 * √(away N m) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (zero_le_one.trans (away_one N m))]
  linarith

theorem root_one (N : ℝ) (n : ℕ) : 1 ≤ √(away N n) := Real.one_le_sqrt.mpr (away_one N n)

/-- The strength of the light with `n` quanta, by the strength with `N` quanta. -/
theorem strength_le {a G N : ℝ} (a0 : 0 ≤ a) (N0 : 0 ≤ N) (hG : a * √(N + 1) ≤ G) (n : ℕ) : a * √((n : ℝ) + 1) ≤ G * √(away N n) := by
  have k : (n : ℝ) + 1 ≤ (N + 1) * away N n := by
    have := le_abs_self ((n : ℝ) - N)
    have := abs_nonneg ((n : ℝ) - N)
    unfold away
    nlinarith
  calc a * √((n : ℝ) + 1) ≤ a * (√(N + 1) * √(away N n)) := by
        rw [← Real.sqrt_mul (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt k) a0
    _ = a * √(N + 1) * √(away N n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)

theorem Still.short {f E : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) (n : ℕ) : ‖φ n‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp (le_hasSum s.one n fun _ _ => sq_nonneg _)

/-- One number of quanta and its two neighbours. -/
theorem Still.three {f E D G : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (s : Still f h A E φ) (f0 : 0 < f) (E0 : 0 ≤ E) (hD : ‖h‖ ≤ D) (hG : ‖A‖ * √(E / f + 1) ≤ G) (n : ℕ) :
    f * away (E / f) n * ‖φ n‖ ≤ (D + f) * ‖φ n‖ + G * √(away (E / f) n) * (‖φ (n - 1)‖ + ‖φ (n + 1)‖) := by
  have N0 : 0 ≤ E / f := by positivity
  have st := strength_le (norm_nonneg A) N0 hG n
  have e : ((E - f * n : ℝ) : ℂ) • φ n = h (φ n) + ((√(n : ℝ) : ℂ) • A (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1))) := by rw [← s.rule n]; abel
  have k := congrArg norm e
  have size : |E - f * n| = f * |(n : ℝ) - E / f| := by
    rw [← abs_of_pos f0, ← abs_mul, abs_of_pos f0, abs_sub_comm]
    congr 1
    field_simp
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, size] at k
  have h1 := (h.le_opNorm (φ n)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have h2 : ‖(√(n : ℝ) : ℂ) • A (φ (n - 1))‖ ≤ G * √(away (E / f) n) * ‖φ (n - 1)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have a := mul_le_mul_of_nonneg_left (A.le_opNorm (φ (n - 1))) (Real.sqrt_nonneg (n : ℝ))
    have b : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have c := mul_le_mul_of_nonneg_left b (norm_nonneg A)
    have d := mul_le_mul_of_nonneg_right (c.trans st) (norm_nonneg (φ (n - 1)))
    linarith
  have h3 : ‖(√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1))‖ ≤ G * √(away (E / f) n) * ‖φ (n + 1)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have a := (adjoint A).le_opNorm (φ (n + 1))
    rw [LinearIsometryEquiv.norm_map] at a
    have b := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg ((n : ℝ) + 1))
    have d := mul_le_mul_of_nonneg_right st (norm_nonneg (φ (n + 1)))
    linarith
  have h4 := (norm_add_le (h (φ n)) _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
  rw [← k] at h4
  unfold away at *
  linarith

/-- **The number of quanta is nearly sharp.** The constant `C` depends on the frequency, on the bound `D` for the energy of the matter, on the bound `G` for the strength of the light, and on the power `k`. It does not depend on the number of quanta. -/
theorem near_number {f D G : ℝ} (f0 : 0 < f) (D0 : 0 ≤ D) (G0 : 0 ≤ G) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h A : W →L[ℂ] W) (E : ℝ) (φ : ℕ → W), 0 ≤ E → Still f h A E φ → ‖h‖ ≤ D → ‖A‖ * √(E / f + 1) ≤ G → ∀ n, ‖φ n‖ * √(away (E / f) n) ^ k ≤ C := by
  induction k with
  | zero => exact ⟨1, zero_le_one, fun h A E φ _ s _ _ n => by rw [pow_zero, mul_one]; exact s.short n⟩
  | succ k ih =>
    obtain ⟨C, C0, hC⟩ := ih
    refine ⟨C * ((D + f) + 2 * 2 ^ k * G) / f, by positivity, fun h A E φ E0 s hD hG n => ?_⟩
    have c := hC h A E φ E0 s hD hG
    set w := √(away (E / f) n) with hw
    have w1 : 1 ≤ w := root_one _ n
    have ww : w ^ 2 = away (E / f) n := Real.sq_sqrt (zero_le_one.trans (away_one _ n))
    have near : ∀ m, w ≤ 2 * √(away (E / f) m) → ‖φ m‖ * w ^ k ≤ 2 ^ k * C := fun m le => by
      have a := pow_le_pow_left₀ (by linarith) le k
      have b := mul_le_mul_of_nonneg_left a (norm_nonneg (φ m))
      have d := mul_le_mul_of_nonneg_left (c m) (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [mul_pow] at b
      linarith
    have n1 := near (n - 1) (root_next (away_next _ n).2.1)
    have n2 := near (n + 1) (root_next (away_next _ n).1)
    have t := s.three f0 E0 hD hG n
    rw [← hw, ← ww] at t
    have t2 := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ w ^ k)
    have p1 : (D + f) * (‖φ n‖ * w ^ k) ≤ (D + f) * C * w := by
      have := mul_le_mul_of_nonneg_left (c n) (by positivity : 0 ≤ D + f)
      have := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ (D + f) * C)
      linarith
    have p2 := mul_le_mul_of_nonneg_left (add_le_add n1 n2) (by positivity : 0 ≤ G * w)
    rw [le_div_iff₀ f0]
    have w0 : 0 < w := by linarith
    refine le_of_mul_le_mul_right ?_ w0
    calc ‖φ n‖ * w ^ (k + 1) * f * w = f * w ^ 2 * ‖φ n‖ * w ^ k := by ring
      _ ≤ _ := t2
      _ = (D + f) * (‖φ n‖ * w ^ k) + G * w * (‖φ (n - 1)‖ * w ^ k + ‖φ (n + 1)‖ * w ^ k) := by ring
      _ ≤ (D + f) * C * w + G * w * (2 ^ k * C + 2 ^ k * C) := add_le_add p1 p2
      _ = _ := by ring

/-- The sum of one over the squares of the distances has a bound that does not depend on the middle `N`. -/
theorem squares_add : ∃ S : ℝ, 0 ≤ S ∧ ∀ (N : ℝ) (B : Finset ℕ), ∑ n ∈ B, (away N n ^ 2)⁻¹ ≤ S := by
  have part : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((1 + (k : ℝ)) ^ 2)⁻¹ ≤ 2 - ((n : ℝ) + 1)⁻¹ := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have k : ((1 + ((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by
        have e : ((n : ℝ) + 1)⁻¹ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹ = (((n : ℝ) + 1) * (n + 2))⁻¹ := by
          push_cast
          field_simp
          ring
        rw [e]
        refine inv_anti₀ (by positivity) ?_
        push_cast
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
  have s0 : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := summable_of_sum_range_le (c := 2) (fun _ => by positivity) fun n => by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n.le_succ) fun _ _ _ => by positivity).trans ((part n).trans ?_)
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have s1 : Summable fun j : ℤ => ((1 + |(j : ℝ)|) ^ 2)⁻¹ := by
    refine Summable.of_nat_of_neg (s0.congr fun n => ?_) (s0.congr fun n => ?_)
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    · rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  refine ⟨4 * ∑' j : ℤ, ((1 + |(j : ℝ)|) ^ 2)⁻¹, by positivity, fun N B => ?_⟩
  have each : ∀ n : ℕ, (away N n ^ 2)⁻¹ ≤ 4 * ((1 + |(((n : ℤ) - ⌊N⌋ : ℤ) : ℝ)|) ^ 2)⁻¹ := fun n => by
    have a : |(((n : ℤ) - ⌊N⌋ : ℤ) : ℝ)| ≤ |(n : ℝ) - N| + 1 := by
      have e : (((n : ℤ) - ⌊N⌋ : ℤ) : ℝ) = (n - N) + Int.fract N := by rw [Int.fract]; push_cast; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (Int.fract_nonneg N)]
      exact (Int.fract_lt_one N).le
    have b := abs_nonneg ((n : ℝ) - N)
    have c : (1 + |(((n : ℤ) - ⌊N⌋ : ℤ) : ℝ)|) ^ 2 ≤ 4 * away N n ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (by unfold away; linarith : 1 + |(((n : ℤ) - ⌊N⌋ : ℤ) : ℝ)| ≤ 2 * away N n) 2
      linarith
    have p : 0 < away N n ^ 2 := pow_pos (zero_lt_one.trans_le (away_one N n)) 2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ p]
    linarith
  refine (Finset.sum_le_sum fun n _ => each n).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have inj : Function.Injective fun n : ℕ => (n : ℤ) - ⌊N⌋ := fun a b e => by simpa using e
  have k := s1.sum_le_tsum (B.map ⟨_, inj⟩) fun _ _ => by positivity
  rwa [Finset.sum_map] at k

#print axioms away_one
#print axioms away_next
#print axioms root_next
#print axioms root_one
#print axioms strength_le
#print axioms Still.short
#print axioms Still.three
#print axioms near_number
#print axioms squares_add
end Nearnumber
