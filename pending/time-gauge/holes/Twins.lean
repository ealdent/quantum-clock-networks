import Howmany
import Manytimes
import Ownclock

/- **A black hole with two sides.** The simplest black hole in quantum gravity with an exact description has two outsides that are joined behind the horizon. For someone outside, each side has the energies `E k`. The state of both sides together is a sum over pairs with the same energy, and the weights are those of heat at the temperature of the black hole. So this is a pair as on the page about a pair's own time. The page asks for its time, for the number of its moments, and for its direction. -/
namespace Twins
open scoped InnerProductSpace ComplexConjugate
open Ownclock

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {κ : Type*} [Fintype κ]

/-- The sum over all states of one side. `β` is one divided by the temperature. -/
noncomputable def Z (E : κ → ℝ) (β : ℝ) : ℝ := ∑ k, Real.exp (-(β * E k))

/-- The same sum with a time `t`. -/
noncomputable def Zt (E : κ → ℝ) (β t : ℝ) : ℂ := ∑ k, Complex.exp (-((β + t * Complex.I) * E k))

/-- The weights of heat. -/
noncomputable def weight (E : κ → ℝ) (β : ℝ) (k : κ) : ℝ := Real.exp (-(β * E k)) / Z E β

theorem Z_pos [Nonempty κ] (E : κ → ℝ) (β : ℝ) : 0 < Z E β := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem weight_pos [Nonempty κ] (E : κ → ℝ) (β : ℝ) (k : κ) : 0 < weight E β k := div_pos (Real.exp_pos _) (Z_pos E β)

theorem weight_sum [Nonempty κ] (E : κ → ℝ) (β : ℝ) : ∑ k, weight E β k = 1 := by
  simp only [weight]
  rw [← Finset.sum_div]
  exact div_self (Z_pos E β).ne'

/-- **The time that the black hole brings along is the time of the outside.** The pair's own movement is, up to a common phase, the movement by the energies `E k`. The own time is the outside time multiplied by the temperature. -/
theorem own_time [Nonempty κ] (E : κ → ℝ) (β t : ℝ) (k : κ) : phase (weight E β k) t = Complex.exp ((-(t * Real.log (Z E β)) : ℝ) * Complex.I) * Complex.exp ((-(β * t * E k) : ℝ) * Complex.I) := by
  rw [phase, weight, Real.log_div (Real.exp_pos _).ne' (Z_pos E β).ne', Real.log_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A movement of the left side alone by the outside time `t`. -/
noncomputable def left (b : OrthonormalBasis (κ × κ) ℂ V) (E : κ → ℝ) (t : ℝ) : V → V := move b fun j _ => Complex.exp ((-(t * E j) : ℝ) * Complex.I)

/-- **Both sides together do not change.** If the time runs forwards on the left and backwards on the right, the black hole stays exactly as it is. -/
theorem unchanging (b : OrthonormalBasis (κ × κ) ℂ V) (E : κ → ℝ) (β t : ℝ) : move b (fun j k => Complex.exp ((-(t * E j) : ℝ) * Complex.I) * Complex.exp (((t * E k) : ℝ) * Complex.I)) (pair b (weight E β)) = pair b (weight E β) := by
  rw [move_pair, pair]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_add]
  congr 1
  rw [show ((-(t * E k) : ℝ) : ℂ) * Complex.I + ((t * E k : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_mul]

/-- **What two moments have in common** is the sum over states with a time, divided by the sum without. -/
theorem overlap [Nonempty κ] (b : OrthonormalBasis (κ × κ) ℂ V) (E : κ → ℝ) (β t : ℝ) : ⟪pair b (weight E β), left b E t (pair b (weight E β))⟫_ℂ = Zt E β t / Z E β := by
  classical
  rw [left, move_pair, pair, sum_inner, Zt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, Finset.sum_eq_single k (fun l _ h => by rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (fun e => h (congrArg Prod.fst e).symm), mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ k) h), inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1, Complex.conj_ofReal]
  have s : (Real.sqrt (weight E β k) : ℂ) * Real.sqrt (weight E β k) = Complex.exp (-(β * E k)) / Z E β := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (weight_pos E β k).le, weight]
    push_cast
    rfl
  calc _ = Complex.exp ((-(t * E k) : ℝ) * Complex.I) * ((Real.sqrt (weight E β k) : ℂ) * Real.sqrt (weight E β k)) := by simp; ring
    _ = _ := by
      rw [s, ← mul_div_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- **How many moments a black hole has.** Take any times. If any two of the moments have at most `δ` in common, their number `K` obeys `K * Z(2β) / Z(β)² ≤ 1 + (K - 1) * δ`. For moments that are completely different this is the exponential of an entropy of the black hole. So the number is finite, however long the outside time runs. -/
theorem moments [Nonempty κ] {J : Type*} [Fintype J] [Nonempty J] (E : κ → ℝ) (β : ℝ) (t : J → ℝ) {δ : ℝ} (differ : ∀ i j, i ≠ j → ‖Zt E β (t j - t i) / Z E β‖ ^ 2 ≤ δ) :
    (Fintype.card J : ℝ) * (Z E (2 * β) / Z E β ^ 2) ≤ 1 + ((Fintype.card J : ℝ) - 1) * δ := by
  have e : ∀ i j, Howmany.common (weight E β) (fun k i => Complex.exp ((-(t i * E k) : ℝ) * Complex.I)) i j = Zt E β (t j - t i) / Z E β := fun i j => by
    rw [Howmany.common, Zt, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_conj, weight, ← Complex.exp_add]
    push_cast
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h := Howmany.most (fun k => (weight_pos E β k).le) (weight_sum E β) (z := fun k i => Complex.exp ((-(t i * E k) : ℝ) * Complex.I)) (fun k i => Complex.norm_exp_ofReal_mul_I _) (δ := δ) (fun i j hij => by rw [e]; exact differ i j hij) Fintype.card_pos
  have s : ∑ k, weight E β k ^ 2 = Z E (2 * β) / Z E β ^ 2 := by
    simp only [weight, div_pow]
    rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rwa [s] at h

/-- **No measurement on the whole black hole finds more moments than this.** Whatever is measured, on both sides together, the number of moments that can be told apart with a chance of at least `s` is at most `Z(β/2)² / (Z(β) * s)`. -/
theorem told [Nonempty κ] {J : Type*} [Fintype J] (b : OrthonormalBasis (κ × κ) ℂ V) (E : κ → ℝ) (β : ℝ) (t : J → ℝ) (B : J → V →L[ℂ] V) (chances : ∀ x, ∑ j, ‖B j x‖ ^ 2 ≤ ‖x‖ ^ 2) {s : ℝ} (right : ∀ j, s ≤ ‖B j (left b E (t j) (pair b (weight E β)))‖ ^ 2) :
    (Fintype.card J : ℝ) * s ≤ Z E (β / 2) ^ 2 / Z E β := by
  set v : κ → V := fun k => (Real.sqrt (weight E β k) : ℂ) • b (k, k) with hv
  have m : ∀ j, left b E (t j) (pair b (weight E β)) = ∑ k, Complex.exp ((-(t j * E k) : ℝ) * Complex.I) • v k := fun j => by
    rw [left, move_pair]
    exact Finset.sum_congr rfl fun k _ => by rw [hv, smul_smul]
  have h := Howmany.told v (z := fun k j => Complex.exp ((-(t j * E k) : ℝ) * Complex.I)) (fun k j => Complex.norm_exp_ofReal_mul_I _) B chances (s := s) (fun j => by rw [← m]; exact right j)
  have n : ∀ k, ‖v k‖ = Real.exp (-(β / 2 * E k)) / Real.sqrt (Z E β) := fun k => by
    rw [hv, norm_smul, b.orthonormal.1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), weight, Real.sqrt_div (Real.exp_pos _).le]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    ring
  have e : (∑ k, ‖v k‖) ^ 2 = Z E (β / 2) ^ 2 / Z E β := by
    simp only [n]
    rw [← Finset.sum_div, div_pow, Real.sq_sqrt (Z_pos E β).le]
    rfl
  rwa [e] at h

/-- **A black hole really has a time.** All energies of one side are different. Then for every number `K` there are `K` outside times such that any two of the moments have at most about `(K - 1) * Z(2β) / Z(β)²` in common, as a probability. For a black hole with a large entropy the last factor is tiny. -/
theorem has [Nonempty κ] {E : κ → ℝ} (inj : Function.Injective E) (β : ℝ) {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ t : ℕ → ℝ, ∀ i j, i < K → j < K → i ≠ j → ‖Zt E β (t j - t i) / Z E β‖ ^ 2 ≤ ((K : ℝ) - 1) * (Z E (2 * β) / Z E β ^ 2 + ε) := by
  obtain ⟨t, ht⟩ := Manytimes.many (P := weight E β) (E := E) (fun k => (weight_pos E β k).le) inj hε K
  refine ⟨t, fun i j hi hj ne => ?_⟩
  have s : ∑ k, weight E β k ^ 2 = Z E (2 * β) / Z E β ^ 2 := by
    simp only [weight, div_pow]
    rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e : Zt E β (t j - t i) / Z E β = Manytimes.common (weight E β) E (t i - t j) := by
    rw [Zt, Manytimes.common, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weight]
    push_cast
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    ring
  rw [e, ← s]
  exact ht i j hi hj ne

/-- **One side alone shows no time.** Any question about one side only, here the left one with the matrix `L`, always has the same answer. -/
theorem one_side [DecidableEq κ] (b : OrthonormalBasis (κ × κ) ℂ V) (p : κ → ℝ) (f : κ → ℂ) (unit : ∀ k, ‖f k‖ = 1) (L : V →L[ℂ] V) (l : κ → κ → ℂ) (onleft : ∀ j k, L (b (j, k)) = ∑ i, l i j • b (i, k)) :
    ⟪move b (fun j _ => f j) (pair b p), L (move b (fun j _ => f j) (pair b p))⟫_ℂ = ⟪pair b p, L (pair b p)⟫_ℂ := by
  have gen : ∀ g : κ → ℂ, ⟪∑ k, g k • b (k, k), L (∑ k, g k • b (k, k))⟫_ℂ = ∑ k, conj (g k) * g k * l k k := fun g => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, inner_sum, Finset.sum_eq_single k]
    · rw [map_smul, inner_smul_left, inner_smul_right, onleft, inner_sum, Finset.sum_eq_single k (fun i _ h => by rw [inner_smul_right, b.orthonormal.2 (fun e => h (congrArg Prod.fst e).symm), mul_zero]) (fun h => absurd (Finset.mem_univ k) h), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      simp
      ring
    · intro m _ h
      rw [map_smul, inner_smul_left, inner_smul_right, onleft, inner_sum, Finset.sum_eq_zero, mul_zero, mul_zero]
      intro i _
      rw [inner_smul_right, b.orthonormal.2 (fun e => h (congrArg Prod.snd e).symm), mul_zero]
    · exact fun h => absurd (Finset.mem_univ k) h
  rw [move_pair, gen, pair, gen]
  refine Finset.sum_congr rfl fun k _ => ?_
  have u : conj (f k) * f k = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]; simp
  rw [map_mul]
  linear_combination (conj ((Real.sqrt (p k) : ℂ)) * Real.sqrt (p k) * l k k) * u

/-- **The past looks like the future.** Ask any question about both sides that has real numbers in the states of sharp energy. A change of description that turns motion around keeps such questions. Then the answer at the time `t` before the middle is the same as at the time `t` after it. So the black hole has a middle and two directions, but not one. -/
theorem mirror (b : OrthonormalBasis (κ × κ) ℂ V) (E : κ → ℝ) (p : κ → ℝ) (X : V →L[ℂ] V) (real : ∀ q r, conj ⟪b q, X (b r)⟫_ℂ = ⟪b q, X (b r)⟫_ℂ) (t : ℝ) :
    ⟪left b E (-t) (pair b p), X (left b E (-t) (pair b p))⟫_ℂ = conj ⟪left b E t (pair b p), X (left b E t (pair b p))⟫_ℂ := by
  have gen : ∀ g : κ → ℂ, ⟪∑ k, g k • b (k, k), X (∑ k, g k • b (k, k))⟫_ℂ = ∑ k, ∑ l, conj (g k) * g l * ⟪b (k, k), X (b (l, l))⟫_ℂ := fun g => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, inner_smul_left, inner_smul_right, mul_assoc]
  have turn : ∀ k, Complex.exp ((-(-t * E k) : ℝ) * Complex.I) = conj (Complex.exp ((-(t * E k) : ℝ) * Complex.I)) := fun k => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  rw [left, left, move_pair, move_pair, gen, gen, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [turn, map_mul, Complex.conj_conj, Complex.conj_ofReal, real]

#print axioms Z_pos
#print axioms weight_pos
#print axioms weight_sum
#print axioms own_time
#print axioms unchanging
#print axioms overlap
#print axioms moments
#print axioms told
#print axioms has
#print axioms one_side
#print axioms mirror
end Twins
