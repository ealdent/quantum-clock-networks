import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.MeanInequalities

/- **How many moments there can be.** A state is a sum of parts with different energies, and part `e` has the weight `P e`. When the state moves, each part only gets a phase, a complex number of length one. How many moments, all different from each other, can such a movement pass through? This page gives the answer. The number is at most one divided by the sum of the squares of the weights. In words of physics it is at most the exponential of the entropy of the weights. It does not matter how long the movement goes on and which energies there are. -/
namespace Howmany
open scoped InnerProductSpace ComplexConjugate
open Filter Topology

variable {κ J : Type*} [Fintype J]

/-- How much moment `j` and moment `k` have in common. `z e j` is the phase of part `e` at moment `j`. -/
noncomputable def common [Fintype κ] (P : κ → ℝ) (z : κ → J → ℂ) (j k : J) : ℂ := ∑ e, (P e : ℂ) * (conj (z e j) * z e k)

omit [Fintype J] in
/-- This is the inner product of the two moments. -/
theorem is_common [Fintype κ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : κ → V) (apart : ∀ e f, e ≠ f → ⟪v e, v f⟫_ℂ = 0) (z : κ → J → ℂ) (j k : J) :
    ⟪∑ e, z e j • v e, ∑ e, z e k • v e⟫_ℂ = common (fun e => ‖v e‖ ^ 2) z j k := by
  classical
  rw [sum_inner, common]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_sum, Finset.sum_eq_single e (fun f _ h => by rw [inner_smul_left, inner_smul_right, apart e f h.symm, mul_zero, mul_zero]) (fun h => absurd (Finset.mem_univ e) h), inner_smul_left, inner_smul_right, show ⟪v e, v e⟫_ℂ = ((‖v e‖ ^ 2 : ℝ) : ℂ) by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl]
  ring

/-- **The moments share at least this much.** -/
theorem share [Fintype κ] {P : κ → ℝ} (pos : ∀ e, 0 ≤ P e) {z : κ → J → ℂ} (unit : ∀ e j, ‖z e j‖ = 1) : (Fintype.card J : ℝ) ^ 2 * ∑ e, P e ^ 2 ≤ ∑ j, ∑ k, ‖common P z j k‖ ^ 2 := by
  classical
  have one : ∀ e j, conj (z e j) * z e j = 1 := fun e j => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]; simp
  have sq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := fun w => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set S : κ → κ → ℂ := fun e f => ∑ j, conj (z e j) * z f j with hS
  have key : ((∑ j, ∑ k, ‖common P z j k‖ ^ 2 : ℝ) : ℂ) = ((∑ e, ∑ f, P e * P f * ‖S e f‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.ofReal_pow, sq, common, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj, hS]
    calc _ = ∑ j, ∑ k, ∑ e, ∑ f, (P e : ℂ) * P f * ((conj (z e j) * z f j) * (z e k * conj (z f k))) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
      _ = ∑ e, ∑ f, ∑ j, ∑ k, (P e : ℂ) * P f * ((conj (z e j) * z f j) * (z e k * conj (z f k))) := by
          have h1 : ∀ j, ∑ k, ∑ e, ∑ f, (P e : ℂ) * P f * ((conj (z e j) * z f j) * (z e k * conj (z f k))) = ∑ e, ∑ f, ∑ k, (P e : ℂ) * P f * ((conj (z e j) * z f j) * (z e k * conj (z f k))) := fun j => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
          simp only [h1]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [Complex.ofReal_inj.mp key, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have d : ‖S e e‖ = Fintype.card J := by simp [hS, one]
  calc _ = P e * P e * ‖S e e‖ ^ 2 := by rw [d]; ring
    _ ≤ _ := Finset.single_le_sum (f := fun f => P e * P f * ‖S e f‖ ^ 2) (fun f _ => mul_nonneg (mul_nonneg (pos e) (pos f)) (sq_nonneg _)) (Finset.mem_univ e)

/-- **The largest number of moments.** The weights add up to one. Any two of the moments have at most `δ` in common, as a probability. Then their number `K` obeys `K * ∑ P² ≤ 1 + (K - 1) * δ`. -/
theorem most [Fintype κ] {P : κ → ℝ} (pos : ∀ e, 0 ≤ P e) (total : ∑ e, P e = 1) {z : κ → J → ℂ} (unit : ∀ e j, ‖z e j‖ = 1) {δ : ℝ} (differ : ∀ j k, j ≠ k → ‖common P z j k‖ ^ 2 ≤ δ) (some_ : 0 < Fintype.card J) :
    (Fintype.card J : ℝ) * ∑ e, P e ^ 2 ≤ 1 + ((Fintype.card J : ℝ) - 1) * δ := by
  classical
  have n : (0 : ℝ) < Fintype.card J := by exact_mod_cast some_
  have self : ∀ j, ‖common P z j j‖ ^ 2 = 1 := fun j => by
    have one : ∀ e, conj (z e j) * z e j = 1 := fun e => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]; simp
    simp only [common, one, mul_one]
    rw [← Complex.ofReal_sum, total]
    simp
  have row : ∀ j, ∑ k, ‖common P z j k‖ ^ 2 ≤ 1 + ((Fintype.card J : ℝ) - 1) * δ := fun j => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), self]
    have : ∑ k ∈ Finset.univ.erase j, ‖common P z j k‖ ^ 2 ≤ ∑ _k ∈ Finset.univ.erase j, δ := Finset.sum_le_sum fun k hk => differ j k (Finset.ne_of_mem_erase hk).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul, Nat.cast_sub some_, Nat.cast_one] at this
    linarith
  have h := (share pos unit).trans (Finset.sum_le_sum fun j _ => row j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc] at h
  exact le_of_mul_le_mul_left h n

/-- **At most as many moments as the entropy allows.** The exponential of minus the entropy is at most the sum of the squares. So the number of completely different moments is at most the exponential of the entropy of the weights. -/
theorem entropy [Fintype κ] {P : κ → ℝ} (pos : ∀ e, 0 ≤ P e) (total : ∑ e, P e = 1) {z : κ → J → ℂ} (unit : ∀ e j, ‖z e j‖ = 1) (differ : ∀ j k, j ≠ k → common P z j k = 0) (some_ : 0 < Fintype.card J) :
    (Fintype.card J : ℝ) ≤ Real.exp (-∑ e, P e * Real.log (P e)) := by
  have m := most pos total unit (δ := 0) (fun j k h => by rw [differ j k h]; simp) some_
  rw [mul_zero, add_zero] at m
  have j := convexOn_exp.map_sum_le (t := Finset.univ) (w := P) (p := fun e => Real.log (P e)) (fun e _ => pos e) total (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at j
  have e : ∑ e, P e * Real.exp (Real.log (P e)) = ∑ e, P e ^ 2 := Finset.sum_congr rfl fun e _ => by
    rcases (pos e).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.exp_log h, pow_two]
  rw [e] at j
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left j (Nat.cast_nonneg _)).trans m

/-- **The same with infinitely many energies.** The weights may be infinitely many. Their sum is one. -/
theorem endless {P : κ → ℝ} (pos : ∀ e, 0 ≤ P e) (total : HasSum P 1) {z : κ → J → ℂ} (unit : ∀ e j, ‖z e j‖ = 1) {g : J → J → ℂ} (is : ∀ j k, HasSum (fun e => (P e : ℂ) * (conj (z e j) * z e k)) (g j k)) {δ : ℝ} (differ : ∀ j k, j ≠ k → ‖g j k‖ ^ 2 ≤ δ) (some_ : 0 < Fintype.card J) (F : Finset κ) :
    (Fintype.card J : ℝ) * ∑ e ∈ F, P e ^ 2 ≤ 1 + ((Fintype.card J : ℝ) - 1) * δ := by
  classical
  have n : (0 : ℝ) < Fintype.card J := by exact_mod_cast some_
  have fin : ∀ G : Finset κ, (Fintype.card J : ℝ) ^ 2 * ∑ e ∈ G, P e ^ 2 ≤ ∑ j, ∑ k, ‖∑ e ∈ G, (P e : ℂ) * (conj (z e j) * z e k)‖ ^ 2 := fun G => by
    have h := share (κ := G) (P := fun e => P e) (fun e => pos e) (z := fun e => z e) (fun e => unit e)
    simp only [common] at h
    rw [Finset.sum_coe_sort G (fun e => P e ^ 2)] at h
    refine h.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [Finset.sum_coe_sort G (fun e => (P e : ℂ) * (conj (z e j) * z e k))]
  have lim : Tendsto (fun G : Finset κ => ∑ j, ∑ k, ‖∑ e ∈ G, (P e : ℂ) * (conj (z e j) * z e k)‖ ^ 2) atTop (𝓝 (∑ j, ∑ k, ‖g j k‖ ^ 2)) :=
    tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ => ((is j k).norm.pow 2)
  have bound : (Fintype.card J : ℝ) ^ 2 * ∑ e ∈ F, P e ^ 2 ≤ ∑ j, ∑ k, ‖g j k‖ ^ 2 := ge_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop F] with G hG
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hG fun e _ _ => sq_nonneg _) (sq_nonneg _)).trans (fin G))
  have self : ∀ j, ‖g j j‖ ^ 2 = 1 := fun j => by
    have one : ∀ e, conj (z e j) * z e j = 1 := fun e => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]; simp
    have a := is j j
    simp only [one, mul_one] at a
    have b : HasSum (fun e => (P e : ℂ)) ((1 : ℝ) : ℂ) := Complex.hasSum_ofReal.mpr total
    rw [a.unique b]
    simp
  have row : ∀ j, ∑ k, ‖g j k‖ ^ 2 ≤ 1 + ((Fintype.card J : ℝ) - 1) * δ := fun j => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), self]
    have : ∑ k ∈ Finset.univ.erase j, ‖g j k‖ ^ 2 ≤ ∑ _k ∈ Finset.univ.erase j, δ := Finset.sum_le_sum fun k hk => differ j k (Finset.ne_of_mem_erase hk).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul, Nat.cast_sub some_, Nat.cast_one] at this
    linarith
  have h := bound.trans (Finset.sum_le_sum fun j _ => row j)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, mul_assoc] at h
  exact le_of_mul_le_mul_left h n

/-- **No measurement can do better.** Now somebody tries to find out by any measurement at which of `K` moments the universe is. The measurement has one outcome for each moment, and `‖B j x‖²` is the chance of the outcome `j` in the state `x`. The chances to be right, added up over all moments, are at most the square of the sum of the roots of the weights. So if one is right with a chance of at least `s` at each moment, there are at most `(∑ √P)² / s` moments. -/
theorem tell [Fintype κ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : κ → V) {z : κ → J → ℂ} (unit : ∀ e j, ‖z e j‖ = 1) (B : J → V →L[ℂ] V) (chances : ∀ x, ∑ j, ‖B j x‖ ^ 2 ≤ ‖x‖ ^ 2) : ∑ j, ‖B j (∑ e, z e j • v e)‖ ^ 2 ≤ (∑ e, ‖v e‖) ^ 2 := by
  have one : ∀ j, ‖B j (∑ e, z e j • v e)‖ ≤ ∑ e, ‖B j (v e)‖ := fun j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun e _ => by rw [map_smul, norm_smul, unit, one_mul])
  calc _ ≤ ∑ j, (∑ e, ‖B j (v e)‖) ^ 2 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (one j) 2
    _ = ∑ e, ∑ f, ∑ j, ‖B j (v e)‖ * ‖B j (v f)‖ := by
      simp only [pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ ≤ ∑ e, ∑ f, ‖v e‖ * ‖v f‖ := Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => by
      refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖B j (v e)‖) (fun j => ‖B j (v f)‖)).trans ?_
      gcongr
      · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, chances _⟩
      · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, chances _⟩
    _ = _ := by rw [pow_two, Finset.sum_mul_sum]

/-- The number of moments that can be told apart with a chance of at least `s`. -/
theorem told [Fintype κ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : κ → V) {z : κ → J → ℂ} (unit : ∀ e j, ‖z e j‖ = 1) (B : J → V →L[ℂ] V) (chances : ∀ x, ∑ j, ‖B j x‖ ^ 2 ≤ ‖x‖ ^ 2) {s : ℝ} (right : ∀ j, s ≤ ‖B j (∑ e, z e j • v e)‖ ^ 2) :
    (Fintype.card J : ℝ) * s ≤ (∑ e, ‖v e‖) ^ 2 := by
  refine le_trans ?_ (tell v unit B chances)
  calc _ = ∑ _j : J, s := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => right j

#print axioms is_common
#print axioms share
#print axioms most
#print axioms entropy
#print axioms endless
#print axioms tell
#print axioms told
end Howmany
