import Backforth

/- **Matter of any kind in light cannot keep its state.** `Backforth` is about an atom with two levels. Here the matter has any finite number of independent states. It has an energy `h`, and it does `g` when it takes a quantum out of one wave and the reverse of `g` when it gives one back. If `g` is its own reverse this is the full interaction, and if not, it is the usual approximation or anything between. Light leaves a state `x` of the matter alone (`Alone`) if `h`, `g` and the reverse of `g` only multiply `x` by numbers: then the matter can stay in `x` whatever the wave does. It is shown that this is the only way in which nothing happens. If light leaves no state alone, then in every state of matter and wave with one exact energy the chance to find the matter in some state `q` is tied to some power of the wave, and this tie has a least size that does not depend on the state (`must_state`, `must`).

The proof goes as in `Backforth`. The amplitudes fall quickly with the distance from the mean number of quanta, with one bound for all states (`falls`). If there were states with weaker and weaker ties, a limit of them would obey the equations with one fixed strength, and in it no question about the matter would have a tie. In such a limit the matter is in one and the same state `x` at every number of quanta (`one_state`), and the equations then say that `h`, `g` and the reverse of `g` only multiply `x` by numbers (`no_solution`). No series of waves is used, only the fact that all connections together are the product of the sums (`Backforth.all_cor`). The energy `h` need not be its own reverse for this. -/
namespace Allmatter
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap Filter Topology
open Truecounts (root)
open Backforth (cor fall fall_sum fall_le fall_nonneg goes_to sums_go cor_goes pull pull_le pull_near pull_ge)

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

section sequences

/-- A sequence that has no connection with itself at the distance zero is zero. -/
theorem none_of {X : ℤ → ℂ} (hX : Summable fun n => ‖X n‖) (h : cor X X 0 = 0) (n : ℤ) : X n = 0 := by
  have e : ∀ n : ℤ, conj (X n) * X (n + 0) = ((‖X n‖ ^ 2 : ℝ) : ℂ) := fun n => by rw [add_zero, Complex.conj_mul']; push_cast; rfl
  have s : Summable fun n : ℤ => conj (X n) * X (n + 0) := by simpa using Backforth.terms hX hX 0 0
  have hs := s.hasSum
  rw [show (∑' n, conj (X n) * X (n + 0)) = 0 from h] at hs
  simp only [e] at hs
  have r : HasSum (fun n : ℤ => ‖X n‖ ^ 2) 0 := Complex.hasSum_ofReal.mp (by simpa using hs)
  have z := (hasSum_zero_iff_of_nonneg fun n => by positivity).mp r
  have := congrFun z n
  simpa using this

/-- If a sequence without connections at other distances obeys an equation between each number, the next and the one before, the equation is empty. -/
theorem three {a : ℤ → ℂ} (ha : Summable fun n => ‖a n‖) (still : ∀ m, m ≠ 0 → cor a a m = 0) (c0 : cor a a 0 ≠ 0) {α β γ : ℂ} (e : ∀ n : ℤ, α * a n + β * a (n + 1) + γ * a (n + -1) = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have key : ∀ i : ℤ, α * cor a a (0 - i) + β * cor a a (1 - i) + γ * cor a a (-1 - i) = 0 := fun i => by
    have t0 := Backforth.terms ha ha i 0
    have t1 := Backforth.terms ha ha i 1
    have t2 := Backforth.terms ha ha i (-1)
    rw [← Backforth.cor_at a a i 0, ← Backforth.cor_at a a i 1, ← Backforth.cor_at a a i (-1), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← (t0.mul_left α).tsum_add (t1.mul_left β), ← ((t0.mul_left α).add (t1.mul_left β)).tsum_add (t2.mul_left γ)]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [add_zero]
    linear_combination conj (a (n + i)) * e n
  have k0 := key 0
  have k1 := key 1
  have k2 := key (-1)
  norm_num at k0 k1 k2
  rw [still 1 (by norm_num), still (-1) (by norm_num)] at k0
  rw [still (-1) (by norm_num), still (-2) (by norm_num)] at k1
  rw [still 1 (by norm_num), still 2 (by norm_num)] at k2
  refine ⟨?_, ?_, ?_⟩
  · simpa [c0] using k0
  · simpa [c0] using k1
  · simpa [c0] using k2

end sequences

section states

/-- A state `y` that is at right angles to everything that is at right angles to the state `x` of length one is a multiple of `x`. -/
theorem along {x y : Q} (hx : ⟪x, x⟫_ℂ = 1) (h : ∀ q : Q, ⟪q, x⟫_ℂ = 0 → ⟪q, y⟫_ℂ = 0) : y = ⟪x, y⟫_ℂ • x := by
  have a : ⟪y - ⟪x, y⟫_ℂ • x, x⟫_ℂ = 0 := by rw [inner_sub_left, inner_smul_left, inner_conj_symm, hx, mul_one, sub_self]
  have b := h _ a
  have c : ⟪y - ⟪x, y⟫_ℂ • x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by rw [inner_sub_right, b, inner_smul_right, a, mul_zero, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp c)

/-- The amplitudes of the state `q` of the matter along a sequence of states. -/
noncomputable def amp (q : Q) (w : ℤ → Q) (n : ℤ) : ℂ := ⟪q, w n⟫_ℂ

theorem amp_sum (q : Q) {w : ℤ → Q} (hw : Summable fun n => ‖w n‖) : Summable fun n => ‖amp q w n‖ :=
  (hw.mul_left ‖q‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_inner_le_norm _ _

variable [CompleteSpace Q]

theorem amp_total (q : Q) {w : ℤ → Q} (hw : Summable fun n => ‖w n‖) : ∑' n, amp q w n = ⟪q, ∑' n, w n⟫_ℂ :=
  ((innerSL ℂ q).hasSum hw.of_norm.hasSum).tsum_eq

/-- If the chance of no state of the matter is tied to a power of the wave, the matter has no amplitude at right angles to the sum of its states. -/
theorem off_small {w : ℤ → Q} (hw : Summable fun n => ‖w n‖) (still : ∀ q : Q, ‖q‖ ≤ 1 → ∀ m : ℤ, m ≠ 0 → cor (amp q w) (amp q w) m = 0) {q : Q} (q1 : ‖q‖ ≤ 1) (hq : ⟪q, ∑' n, w n⟫_ℂ = 0) (n : ℤ) : ⟪q, w n⟫_ℂ = 0 := by
  have all := (Backforth.all_cor (amp_sum q hw) (amp_sum q hw)).2
  rw [tsum_eq_single 0 (still q q1), amp_total q hw, hq, mul_zero] at all
  exact none_of (amp_sum q hw) all n

/-- The same for a state `q` of any length. -/
theorem off {w : ℤ → Q} (hw : Summable fun n => ‖w n‖) (still : ∀ q : Q, ‖q‖ ≤ 1 → ∀ m : ℤ, m ≠ 0 → cor (amp q w) (amp q w) m = 0) {q : Q} (hq : ⟪q, ∑' n, w n⟫_ℂ = 0) (n : ℤ) : ⟪q, w n⟫_ℂ = 0 := by
  have p : (0 : ℝ) < 1 + ‖q‖ := by positivity
  have c0 : (((1 + ‖q‖)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr p).ne'
  have small : ‖(((1 + ‖q‖)⁻¹ : ℝ) : ℂ) • q‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p]
    linarith [norm_nonneg q]
  have h := off_small hw still small (by rw [inner_smul_left, hq, mul_zero]) n
  rw [inner_smul_left, Complex.conj_ofReal] at h
  exact (mul_eq_zero.mp h).resolve_left c0

/-- **In a state without ties the matter is in one state at all numbers of quanta.** If the chance of no state of the matter is tied to a power of the wave, there is a state `x` of length one of which all states of the sequence are multiples. -/
theorem one_state {w : ℤ → Q} (hw : Summable fun n => ‖w n‖) (still : ∀ q : Q, ‖q‖ ≤ 1 → ∀ m : ℤ, m ≠ 0 → cor (amp q w) (amp q w) m = 0) {n₀ : ℤ} (some : w n₀ ≠ 0) : ∃ x : Q, ‖x‖ = 1 ∧ ∀ n, w n = amp x w n • x := by
  have s0 : ∑' n, w n ≠ 0 := fun z => some (inner_self_eq_zero.mp (off hw still (q := w n₀) (by rw [z, inner_zero_right]) n₀))
  have p : 0 < ‖∑' n, w n‖ := norm_pos_iff.mpr s0
  have c0 : (((‖∑' n, w n‖)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr p).ne'
  have x1 : ‖(((‖∑' n, w n‖)⁻¹ : ℝ) : ℂ) • ∑' n, w n‖ = 1 := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
  refine ⟨_, x1, fun n => along (by rw [inner_self_eq_norm_sq_to_K, x1]; simp) (fun q hq => off hw still ?_ n)⟩
  rw [inner_smul_right] at hq
  exact (mul_eq_zero.mp hq).resolve_left c0

/-- Light leaves the state `x` of the matter alone: its energy `h`, what it does when it takes a quantum out, and what it does when it gives one back only multiply `x` by numbers. -/
def Alone (h g : Q →L[ℂ] Q) : Prop := ∃ x : Q, x ≠ 0 ∧ (∃ c : ℂ, h x = c • x) ∧ (∃ c : ℂ, g x = c • x) ∧ ∃ c : ℂ, adjoint g x = c • x

/-- **Without ties, light leaves a state alone.** Let the states `w n` of the matter at the numbers of quanta `n` obey the exact equations of matter in a strong wave. If the chance of no state of the matter has a connection with a power of the wave, and the sequence is not zero, then light leaves a state of the matter alone. -/
theorem no_solution {w : ℤ → Q} (hw : Summable fun n => ‖w n‖) {f φ ρ : ℝ} (r0 : ρ ≠ 0) {h g : Q →L[ℂ] Q}
    (eq : ∀ n : ℤ, ((f * (φ - n) : ℝ) : ℂ) • w n - h (w n) = (ρ : ℂ) • (g (w (n + 1)) + adjoint g (w (n + -1))))
    (still : ∀ q : Q, ‖q‖ ≤ 1 → ∀ m : ℤ, m ≠ 0 → cor (amp q w) (amp q w) m = 0) {n₀ : ℤ} (some : w n₀ ≠ 0) : Alone h g := by
  obtain ⟨x, x1, hx⟩ := one_state hw still some
  have P : (ρ : ℂ) ≠ 0 := by exact_mod_cast r0
  have xx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, x1]; simp
  have a0 : cor (amp x w) (amp x w) 0 ≠ 0 := fun z => some (by rw [hx n₀, none_of (amp_sum x hw) z n₀, zero_smul])
  have all : ∀ q : Q, ⟪q, x⟫_ℂ = 0 → ⟪q, h x⟫_ℂ = 0 ∧ ⟪q, g x⟫_ℂ = 0 ∧ ⟪q, adjoint g x⟫_ℂ = 0 := fun q hq => by
    have e : ∀ n : ℤ, -⟪q, h x⟫_ℂ * amp x w n + -(ρ * ⟪q, g x⟫_ℂ) * amp x w (n + 1) + -(ρ * ⟪q, adjoint g x⟫_ℂ) * amp x w (n + -1) = 0 := fun n => by
      have k := congrArg (fun y => ⟪q, y⟫_ℂ) (eq n)
      rw [hx n, hx (n + 1), hx (n + -1)] at k
      simp only [map_smul, inner_sub_right, inner_add_right, inner_smul_right, hq, mul_zero, zero_sub] at k
      linear_combination k
    obtain ⟨z1, z2, z3⟩ := three (amp_sum x hw) (still x x1.le) a0 e
    exact ⟨neg_eq_zero.mp z1, (mul_eq_zero.mp (neg_eq_zero.mp z2)).resolve_left P, (mul_eq_zero.mp (neg_eq_zero.mp z3)).resolve_left P⟩
  have x0 : x ≠ 0 := fun z => by rw [z, norm_zero] at x1; exact zero_ne_one x1
  exact ⟨x, x0, ⟨_, along xx fun q hq => (all q hq).1⟩, ⟨_, along xx fun q hq => (all q hq).2.1⟩, ⟨_, along xx fun q hq => (all q hq).2.2⟩⟩

end states

section falling

/-- The number that ties each amplitude to its neighbours. -/
noncomputable def room (f : ℝ) (h g : Q →L[ℂ] Q) : ℝ := 2 + (‖h‖ + ‖g‖) / f

/-- The number of the common bound. It depends only on the frequency of the wave and on the sizes of `h` and `g`. -/
noncomputable def cap (f : ℝ) (h g : Q →L[ℂ] Q) : ℝ := room f h g * (3 * (2 ^ 1 * (room f h g * (3 * (2 ^ 0 * 1)))))

theorem cap_nonneg {f : ℝ} (f0 : 0 < f) (h g : Q →L[ℂ] Q) : 0 ≤ cap f h g := by unfold cap room; positivity

/-- Each amplitude is tied to its neighbours with a strength that falls with the distance from the mean number of quanta. -/
theorem tied {x : ℤ → Q} {R : ℤ → ℝ} {f φ : ℝ} {h g g' : Q →L[ℂ] Q} (f0 : 0 < f) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (hR : ∀ n, |R n| ≤ 1) (gg : ‖g'‖ ≤ ‖g‖)
    (ex : ∀ n : ℤ, ((f * (φ - n) : ℝ) : ℂ) • x n - h (x n) = (R (n + 1) : ℂ) • g (x (n + 1)) + (R n : ℂ) • g' (x (n - 1))) (n : ℤ) :
    (1 + |(n : ℝ)|) * ‖x n‖ ≤ room f h g * (‖x (n - 1)‖ + ‖x n‖ + ‖x (n + 1)‖) := by
  have e : ((f * (φ - n) : ℝ) : ℂ) • x n = h (x n) + ((R (n + 1) : ℂ) • g (x (n + 1)) + (R n : ℂ) • g' (x (n - 1))) := by rw [← ex n, add_sub_cancel]
  have nn := congrArg norm e
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos f0] at nn
  have b1 : ‖h (x n)‖ ≤ ‖h‖ * ‖x n‖ := h.le_opNorm _
  have b2 : ‖(R (n + 1) : ℂ) • g (x (n + 1))‖ ≤ ‖g‖ * ‖x (n + 1)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR _)).trans (g.le_opNorm _)
  have b3 : ‖(R n : ℂ) • g' (x (n - 1))‖ ≤ ‖g‖ * ‖x (n - 1)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hR _)).trans ((g'.le_opNorm _).trans (mul_le_mul_of_nonneg_right gg (norm_nonneg _)))
  have b := (norm_add_le (h (x n)) ((R (n + 1) : ℂ) • g (x (n + 1)) + (R n : ℂ) • g' (x (n - 1)))).trans (add_le_add_left (norm_add_le ((R (n + 1) : ℂ) • g (x (n + 1))) ((R n : ℂ) • g' (x (n - 1)))) _)
  have c : |(n : ℝ)| ≤ |φ - n| + 1 := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) φ
    rw [abs_sub_comm, abs_of_nonneg φ0] at this
    linarith
  set P := ‖x n‖
  set A := ‖x (n - 1)‖
  set B := ‖x (n + 1)‖
  have P0 : 0 ≤ P := norm_nonneg _
  have A0 : 0 ≤ A := norm_nonneg _
  have B0 : 0 ≤ B := norm_nonneg _
  have H0 : 0 ≤ ‖h‖ := norm_nonneg _
  have G0 : 0 ≤ ‖g‖ := norm_nonneg _
  have s : f * (|φ - n| * P) ≤ (‖h‖ + ‖g‖) * (A + P + B) := by
    have : 0 ≤ ‖h‖ * (A + B) := mul_nonneg H0 (by positivity)
    have : 0 ≤ ‖g‖ * P := mul_nonneg G0 P0
    nlinarith
  have s' : |φ - n| * P ≤ (‖h‖ + ‖g‖) / f * (A + P + B) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ f0]
    linarith
  have t : (1 + |(n : ℝ)|) * P ≤ (2 + |φ - n|) * P := mul_le_mul_of_nonneg_right (by linarith) P0
  rw [room]
  nlinarith

/-- The bound for a sequence that obeys the equations of matter and wave, with any strengths up to one. -/
theorem falls {x : ℤ → Q} {R : ℤ → ℝ} {f φ : ℝ} {h g g' : Q →L[ℂ] Q} (f0 : 0 < f) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (hR : ∀ n, |R n| ≤ 1) (gg : ‖g'‖ ≤ ‖g‖) (hx : ∀ n, ‖x n‖ ≤ 1)
    (ex : ∀ n : ℤ, ((f * (φ - n) : ℝ) : ℂ) • x n - h (x n) = (R (n + 1) : ℂ) • g (x (n + 1)) + (R n : ℂ) • g' (x (n - 1))) (n : ℤ) : ‖x n‖ ≤ cap f h g * fall n := by
  have K0 : 0 ≤ room f h g := by unfold room; positivity
  have h0 := Backforth.faster (P := fun n => ‖x n‖) K0 (tied f0 φ0 φ1 hR gg ex) 0 zero_le_one fun n => by simpa using hx n
  have h1 := Backforth.faster (P := fun n => ‖x n‖) K0 (tied f0 φ0 φ1 hR gg ex) 1 (by positivity) h0
  have h := h1 n
  rw [fall, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

end falling

section sharp
variable [CompleteSpace Q]

/-- Matter and one wave in a state with one exact energy, written in numbers of quanta. `v n` is the state of the matter that belongs to `n` quanta. The matter has the energy `h`, the wave has the frequency `f`, and `g` is what the matter does when it takes a quantum out, at the strength of `N` quanta. -/
structure Sharp (f E : ℝ) (N : ℕ) (h g : Q →L[ℂ] Q) (v : ℕ → Q) : Prop where
  sum : Summable fun n => ‖v n‖ ^ 2
  one : ∑' n, ‖v n‖ ^ 2 = 1
  eq : ∀ n : ℕ, ((E - f * n : ℝ) : ℂ) • v n - h (v n) = (root N (n + 1) : ℂ) • g (v (n + 1)) + (root N n : ℂ) • adjoint g (v (n - 1))

end sharp

variable {f E : ℝ} {N : ℕ} {h g : Q →L[ℂ] Q} {v : ℕ → Q}

/-- The sequence with zeros below the empty wave, counted from the number `k`. -/
noncomputable def seen (v : ℕ → Q) (k n : ℤ) : Q := if 0 ≤ n + k then v (n + k).toNat else 0

omit [InnerProductSpace ℂ Q] in
theorem seen_nat (v : ℕ → Q) {k n : ℤ} {m : ℕ} (e : n + k = m) : seen v k n = v m := by rw [seen, e, if_pos (Int.natCast_nonneg m), Int.toNat_natCast]

omit [InnerProductSpace ℂ Q] in
theorem seen_le {b : ℝ} (b0 : 0 ≤ b) (hv : ∀ n, ‖v n‖ ≤ b) (k n : ℤ) : ‖seen v k n‖ ≤ b := by
  rw [seen]
  split
  · exact hv _
  · simpa using b0

/-- The amplitudes of a state `q` of the matter, counted from the number `k`. -/
theorem amp_seen (q : Q) (v : ℕ → Q) (k n : ℤ) : amp q (seen v k) n = Backforth.seen (fun n => ⟪q, v n⟫_ℂ) k n := by
  rw [amp, seen, Backforth.seen]
  split
  · rfl
  · exact inner_zero_right _

/-- The connections of the amplitudes of a state `q`, in numbers of quanta. -/
theorem seen_cor (q : Q) (v : ℕ → Q) (k : ℤ) (m : ℕ) : cor (amp q (seen v k)) (amp q (seen v k)) m = ∑' n, conj ⟪q, v n⟫_ℂ * ⟪q, v (n + m)⟫_ℂ := by
  rw [show amp q (seen v k) = Backforth.seen (fun n => ⟪q, v n⟫_ℂ) k from funext fun n => amp_seen q v k n, Backforth.seen_cor]

/-- The equations, counted from the number `k`. -/
theorem seen_eq {g' : Q →L[ℂ] Q} (e : ∀ n : ℕ, ((E - f * n : ℝ) : ℂ) • v n - h (v n) = (root N (n + 1) : ℂ) • g (v (n + 1)) + (root N n : ℂ) • g' (v (n - 1))) {φ : ℝ} {k : ℤ} (hE : E = f * (k + φ)) (n : ℤ) :
    ((f * (φ - n) : ℝ) : ℂ) • seen v k n - h (seen v k n) = (pull 1 N k (n + 1) : ℂ) • g (seen v k (n + 1)) + (pull 1 N k n : ℂ) • g' (seen v k (n - 1)) := by
  rcases le_or_gt 0 (n + k) with p0 | p0
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le p0
    have e' : (n : ℝ) + k = m := by exact_mod_cast hm
    have c : f * (φ - n) = E - f * m := by rw [hE, ← e']; ring
    rw [c, seen_nat v hm, e m, Backforth.pull_nat 1 N hm, Backforth.pull_nat 1 N (m := m + 1) (by push_cast; linarith), seen_nat v (m := m + 1) (by push_cast; linarith), one_mul, one_mul]
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · simp [Backforth.root_zero]
    · rw [seen_nat v (n := n - 1) (m := m - 1) (by push_cast [Nat.cast_sub (Nat.succ_le_of_lt m0)]; linarith)]
  · rw [Backforth.pull_none 1 N (by linarith), Backforth.pull_none 1 N p0.le, seen, if_neg (not_le.mpr p0)]
    simp

variable [CompleteSpace Q]

theorem Sharp.small (s : Sharp f E N h g v) (n : ℕ) : ‖v n‖ ≤ 1 := by
  have a := s.sum.le_tsum n fun _ _ => by positivity
  rw [s.one] at a
  nlinarith [norm_nonneg (v n)]

/-- The bound of a state, counted from its mean number of quanta. The number does not depend on the state. -/
theorem Sharp.falls (s : Sharp f E N h g v) (f0 : 0 < f) (n : ℤ) : ‖seen v ⌊E / f⌋ n‖ ≤ cap f h g * fall n := by
  have hE : E = f * (⌊E / f⌋ + Int.fract (E / f)) := by rw [Int.floor_add_fract]; field_simp
  exact _root_.Allmatter.falls f0 (Int.fract_nonneg _) (Int.fract_lt_one _).le (fun n => (pull_le 1 N _ n).trans_eq abs_one) (by rw [LinearIsometryEquiv.norm_map]) (seen_le zero_le_one s.small _) (seen_eq s.eq hE) n

/-- The chances of all numbers of quanta add up to one, counted from any number. -/
theorem Sharp.whole (s : Sharp f E N h g v) (k : ℤ) : ∑' n, ((‖seen v k n‖ ^ 2 : ℝ) : ℂ) = 1 := by
  rw [Backforth.from_zero _ k fun n hn => by rw [seen, if_neg (not_le.mpr hn)]; simp, ← Complex.ofReal_one, ← s.one, Complex.ofReal_tsum]
  exact tsum_congr fun n => by rw [seen_nat v (m := n) (by ring)]

section question

/-- The question whether the matter is in the state `q`. If `q` has the length one, the answer is the chance of `q`. -/
noncomputable def ask (q : Q) : Q →L[ℂ] Q := (innerSL ℂ q).smulRight q

omit [CompleteSpace Q] in
theorem ask_apply (q w : Q) : ask q w = ⟪q, w⟫_ℂ • q := rfl

/-- The question can be asked. -/
theorem ask_sym (q : Q) : adjoint (ask q) = ask q := by
  refine ((eq_adjoint_iff (ask q) (ask q)).mpr fun x y => ?_).symm
  rw [ask_apply, ask_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

omit [CompleteSpace Q] in
theorem ask_small {q : Q} (q1 : ‖q‖ ≤ 1) : ‖ask q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [ask_apply, norm_smul, one_mul]
  have a := norm_inner_le_norm (𝕜 := ℂ) q w
  have b : ‖q‖ * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) q1
  exact (mul_le_of_le_one_right (norm_nonneg _) q1).trans (a.trans b)

omit [CompleteSpace Q] in
theorem ask_inner (q x y : Q) : ⟪x, ask q y⟫_ℂ = conj ⟪q, x⟫_ℂ * ⟪q, y⟫_ℂ := by rw [ask_apply, inner_smul_right, inner_conj_symm, mul_comm]

end question

/-- The tie for a state `q` of length at most one. `must_state` is the same for a state of length one. -/
theorem must_some [FiniteDimensional ℂ Q] {σ : ℝ} (f0 : 0 < f) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (E : ℝ) (v : ℕ → Q), Sharp f E N h g v → f * (σ * N) ≤ E →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ ∃ q : Q, ‖q‖ ≤ 1 ∧ c₀ ≤ ‖∑' n, conj ⟪q, v n⟫_ℂ * ⟪q, v (n + m)⟫_ℂ‖ := by
  have proper : ProperSpace Q := FiniteDimensional.proper ℂ Q
  by_contra no'
  push_neg at no'
  -- otherwise there is a sequence of states in which the ties become weaker and weaker
  have pick : ∀ j : ℕ, ∃ N : ℕ, j + ⌈2 / σ⌉₊ ≤ N ∧ ∃ (E : ℝ) (v : ℕ → Q), Sharp f E N h g v ∧ f * (σ * N) ≤ E ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j → ∀ q : Q, ‖q‖ ≤ 1 → ‖∑' n, conj ⟪q, v n⟫_ℂ * ⟪q, v (n + m)⟫_ℂ‖ < 1 / ((j : ℝ) + 1) := fun j => no' _ (by positivity) j _
  choose N hN E v sharp much weak using pick
  have C0 : 0 ≤ cap f h g := cap_nonneg f0 h g
  let k : ℕ → ℤ := fun j => ⌊E j / f⌋
  have share : ∀ j, σ * N j ≤ E j / f := fun j => by rw [le_div_iff₀ f0]; linarith [much j]
  have k0 : ∀ j, 0 ≤ k j := fun j => Int.floor_nonneg.mpr (le_trans (by positivity) (share j))
  have bx : ∀ j n, ‖seen (v j) (k j) n‖ ≤ cap f h g * fall n := fun j n => (sharp j).falls f0 n
  choose x lx gx using fun n => goes_to fun j => bx j n
  obtain ⟨φ, -, gφ⟩ := goes_to (g := fun j => Int.fract (E j / f)) (b := 1) fun j => by rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  obtain ⟨ρ, -, gρ⟩ := goes_to (g := fun j => pull 1 (N j) (k j) 0) (b := |1|) fun j => pull_le _ _ _ _
  -- the strengths have one limit, and it is not zero
  have r0 : ρ ≠ 0 := fun z => by
    have l : |(1 : ℝ)| * √(σ / 2) ≤ |ρ| := ge_of_tendsto' ((continuous_abs.tendsto _).comp gρ) fun j => pull_ge 1 s0 s1 (le_trans (Nat.le_ceil _) (by exact_mod_cast (Nat.le_add_left _ _).trans (hN j))) (share j)
    rw [z, abs_zero] at l
    have : 0 < |(1 : ℝ)| * √(σ / 2) := by positivity
    linarith
  have grow : Tendsto (fun j => (N j : ℝ)) (hyperfilter ℕ) atTop := (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => (Nat.le_add_right j _).trans (hN j)) tendsto_id)).mono_left Nat.hyperfilter_le_atTop
  have same : ∀ n, Tendsto (fun j => pull 1 (N j) (k j) n) (hyperfilter ℕ) (𝓝 ρ) := fun n => by
    have z : Tendsto (fun j => |(1 : ℝ)| * √(|(n : ℝ)| / N j)) (hyperfilter ℕ) (𝓝 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp (grow.const_div_atTop |(n : ℝ)|)).const_mul |(1 : ℝ)|
      simpa using h
    have h := (squeeze_zero_norm (fun j => pull_near 1 (N j) (k0 j) n) z).add gρ
    simpa using h
  have equation : ∀ n : ℤ, ((f * (φ - n) : ℝ) : ℂ) • x n - h (x n) = (ρ : ℂ) • (g (x (n + 1)) + adjoint g (x (n + -1))) := fun n => by
    have hE : ∀ j, E j = f * (k j + Int.fract (E j / f)) := fun j => by rw [Int.floor_add_fract]; field_simp
    have l : Tendsto (fun j => ((f * (Int.fract (E j / f) - n) : ℝ) : ℂ) • seen (v j) (k j) n - h (seen (v j) (k j) n)) (hyperfilter ℕ) (𝓝 (((f * (φ - n) : ℝ) : ℂ) • x n - h (x n))) :=
      (((Complex.continuous_ofReal.tendsto _).comp ((gφ.sub_const (n : ℝ)).const_mul f)).smul (gx n)).sub ((h.continuous.tendsto _).comp (gx n))
    have r : Tendsto (fun j => (pull 1 (N j) (k j) (n + 1) : ℂ) • g (seen (v j) (k j) (n + 1)) + (pull 1 (N j) (k j) n : ℂ) • adjoint g (seen (v j) (k j) (n - 1))) (hyperfilter ℕ) (𝓝 ((ρ : ℂ) • g (x (n + 1)) + (ρ : ℂ) • adjoint g (x (n - 1)))) :=
      (((Complex.continuous_ofReal.tendsto _).comp (same _)).smul ((g.continuous.tendsto _).comp (gx _))).add (((Complex.continuous_ofReal.tendsto _).comp (same _)).smul (((adjoint g).continuous.tendsto _).comp (gx _)))
    rw [smul_add, show n + -1 = n - 1 by ring]
    exact tendsto_nhds_unique l (r.congr fun j => (seen_eq (sharp j).eq (hE j) n).symm)
  have still : ∀ q : Q, ‖q‖ ≤ 1 → ∀ m : ℕ, 1 ≤ m → cor (amp q x) (amp q x) m = 0 := fun q q1 m m1 => by
    have small : ∀ {y : Q} {n : ℤ}, ‖y‖ ≤ cap f h g * fall n → ‖⟪q, y⟫_ℂ‖ ≤ cap f h g * fall n := fun {y n} hy => (norm_inner_le_norm q y).trans ((mul_le_of_le_one_left (norm_nonneg _) q1).trans hy)
    have cx := cor_goes (x := fun j => amp q (seen (v j) (k j))) (z := amp q x) C0 (fun j n => small (bx j n)) (fun n => small (lx n)) (fun n => ((innerSL ℂ q).continuous.tendsto _).comp (gx n)) m
    have z : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    refine tendsto_nhds_unique cx (squeeze_zero_norm' ?_ z)
    refine Nat.hyperfilter_le_atTop ?_
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [seen_cor]
    exact (weak j m m1 hj q q1).le
  have still' : ∀ q : Q, ‖q‖ ≤ 1 → ∀ m : ℤ, m ≠ 0 → cor (amp q x) (amp q x) m = 0 := fun q q1 m m0 => by
    rcases lt_or_gt_of_ne m0 with lt | gt
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr lt.le)
      have e := Backforth.cor_conj (amp q x) (amp q x) n
      rw [still q q1 n (by omega), map_zero, ← hn, neg_neg] at e
      exact e.symm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le gt.le
      exact still q q1 n (by omega)
  -- the limit is not zero
  have all : ∑' n, ((‖x n‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have small : ∀ {y : Q} {n : ℤ}, ‖y‖ ≤ cap f h g * fall n → ‖((‖y‖ ^ 2 : ℝ) : ℂ)‖ ≤ cap f h g * fall n * cap f h g := fun {y n} hy => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul hy (hy.trans (mul_le_of_le_one_right C0 (fall_le _))) (norm_nonneg _) (mul_nonneg C0 (fall_nonneg _))
    have go := sums_go (x := fun j n => ((‖seen (v j) (k j) n‖ ^ 2 : ℝ) : ℂ)) (y := fun n => ((‖x n‖ ^ 2 : ℝ) : ℂ)) ((fall_sum.mul_left _).mul_right _) (fun j n => small (bx j n)) (fun n => small (lx n))
      fun n => (Complex.continuous_ofReal.tendsto _).comp (((continuous_norm.tendsto _).comp (gx n)).pow 2)
    exact tendsto_nhds_unique go (by simpa only [(sharp _).whole] using tendsto_const_nhds)
  have some : ∃ n, x n ≠ 0 := by
    by_contra z
    push_neg at z
    simp [z] at all
  obtain ⟨n₀, hn₀⟩ := some
  exact no (no_solution ((fall_sum.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) lx) r0 equation still' hn₀)

omit [CompleteSpace Q] in
/-- A tie of a state of length at most one is at most the tie of the state of length one in the same direction. -/
theorem unit_state {v : ℕ → Q} {m : ℕ} {q : Q} (q1 : ‖q‖ ≤ 1) {c : ℝ} (c0 : 0 < c) (hq : c ≤ ‖∑' n, conj ⟪q, v n⟫_ℂ * ⟪q, v (n + m)⟫_ℂ‖) : ∃ x : Q, ‖x‖ = 1 ∧ c ≤ ‖∑' n, conj ⟪x, v n⟫_ℂ * ⟪x, v (n + m)⟫_ℂ‖ := by
  have ne : q ≠ 0 := fun z => by
    rw [z] at hq
    simp only [inner_zero_left, map_zero, mul_zero, tsum_zero, norm_zero] at hq
    linarith
  have p : 0 < ‖q‖ := norm_pos_iff.mpr ne
  have r1 : 1 ≤ ‖q‖⁻¹ := (one_le_inv₀ p).mpr q1
  refine ⟨((‖q‖⁻¹ : ℝ) : ℂ) • q, by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne'], ?_⟩
  have e : ∀ n, conj ⟪((‖q‖⁻¹ : ℝ) : ℂ) • q, v n⟫_ℂ * ⟪((‖q‖⁻¹ : ℝ) : ℂ) • q, v (n + m)⟫_ℂ = ((‖q‖⁻¹ * ‖q‖⁻¹ : ℝ) : ℂ) * (conj ⟪q, v n⟫_ℂ * ⟪q, v (n + m)⟫_ℂ) := fun n => by
    rw [inner_smul_left, inner_smul_left, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    ring
  rw [tsum_congr e, tsum_mul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr p) (inv_pos.mpr p))]
  have : 1 ≤ ‖q‖⁻¹ * ‖q‖⁻¹ := one_le_mul_of_one_le_of_one_le r1 r1
  exact hq.trans (le_mul_of_one_le_left (norm_nonneg _) this)

/-- **Matter in light has to change, unless light leaves one of its states alone.** The matter has finitely many independent states, the energy `h`, and it does `g` when it takes a quantum out of the wave and the reverse of `g` when it gives one back. Light leaves no state of the matter alone. Then in every state of matter and wave with one exact energy, the chance to find the matter in some state `q` is tied to a power of the wave. The numbers `c₀` and `M₀` depend only on the frequency `f` of the wave, on `h` and `g`, and on the share `σ` of quanta, and not on the state. -/
theorem must_state [FiniteDimensional ℂ Q] {σ : ℝ} (f0 : 0 < f) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (E : ℝ) (v : ℕ → Q), Sharp f E N h g v → f * (σ * N) ≤ E →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ ∃ q : Q, ‖q‖ = 1 ∧ c₀ ≤ ‖∑' n, conj ⟪q, v n⟫_ℂ * ⟪q, v (n + m)⟫_ℂ‖ := by
  obtain ⟨c₀, c0, M₀, N₀, all⟩ := must_some f0 no s0 s1
  refine ⟨c₀, c0, M₀, N₀, fun N hN E v sharp much => ?_⟩
  obtain ⟨m, m1, mM, q, q1, hq⟩ := all N hN E v sharp much
  exact ⟨m, m1, mM, unit_state q1 c0 hq⟩

/-- **The same for a quantity that can be measured.** Under the conditions of `must_state` there is a quantity `B` of the matter, which is its own reverse and at most one in size, whose connection with a power of the wave is at least `c₀`. It is the question whether the matter is in a certain state `q` of length one, and what it shows is the chance of `q`. -/
theorem must [FiniteDimensional ℂ Q] {σ : ℝ} (f0 : 0 < f) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (E : ℝ) (v : ℕ → Q), Sharp f E N h g v → f * (σ * N) ≤ E →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ ∃ B : Q →L[ℂ] Q, adjoint B = B ∧ ‖B‖ ≤ 1 ∧ c₀ ≤ ‖∑' n, ⟪v n, B (v (n + m))⟫_ℂ‖ := by
  obtain ⟨c₀, c0, M₀, N₀, all⟩ := must_state f0 no s0 s1
  refine ⟨c₀, c0, M₀, N₀, fun N hN E v sharp much => ?_⟩
  obtain ⟨m, m1, mM, q, q1, hq⟩ := all N hN E v sharp much
  refine ⟨m, m1, mM, ask q, ask_sym q, ask_small q1.le, ?_⟩
  simpa only [ask_inner] using hq

#print axioms none_of
#print axioms three
#print axioms along
#print axioms amp_sum
#print axioms amp_total
#print axioms off_small
#print axioms off
#print axioms one_state
#print axioms no_solution
#print axioms cap_nonneg
#print axioms tied
#print axioms falls
#print axioms seen_nat
#print axioms seen_le
#print axioms amp_seen
#print axioms seen_cor
#print axioms seen_eq
#print axioms Sharp.small
#print axioms Sharp.falls
#print axioms Sharp.whole
#print axioms ask_apply
#print axioms ask_sym
#print axioms ask_small
#print axioms ask_inner
#print axioms must_some
#print axioms unit_state
#print axioms must_state
#print axioms must
end Allmatter
