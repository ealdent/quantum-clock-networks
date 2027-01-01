import Arises
import Mathlib.Analysis.InnerProductSpace.Basic

/- Two clocks in one universe. The same changes `V x` of the universe take the questions of the one to questions of the one, and the questions of the other to questions of the other. -/
namespace InStep
open Arises

/-- Shifts that add up, and that stay small for small changes, are proportional to the change. -/
theorem rate {a : ℝ → ℝ} (add : ∀ x y, a (x + y) = a x + a y) {b M : ℝ} (b0 : 0 < b) (small : ∀ x, |x| < b → |a x| ≤ M) (x : ℝ) : a x = a 1 * x := by
  let A : ℝ →+ ℝ := { toFun := a, map_zero' := by have := add 0 0; rw [add_zero] at this; linarith, map_add' := add }
  have int : ∀ (n : ℤ) x, a (n * x) = n * a x := fun n x => by have := A.map_zsmul x n; simpa [A, zsmul_eq_mul] using this
  have nat : ∀ (n : ℕ) x, a (n * x) = n * a x := fun n x => by exact_mod_cast int n x
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have eN : 1 / (N : ℝ) < b := by rw [div_lt_iff₀ N0]; rw [div_lt_iff₀ b0] at hN; linarith
  have aN : a 1 = N * a (1 / N) := by rw [← nat, mul_div_cancel₀ _ N0.ne']
  by_contra ne
  have p0 : 0 < |a x - a 1 * x| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (small 0 (by simpa using b0))
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + |a 1| * b) / |a x - a 1 * x|)
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have big : M + |a 1| * b < n * |a x - a 1 * x| := by rwa [div_lt_iff₀ p0] at hn
  let k : ℤ := ⌊(N : ℝ) * (n * x)⌋
  have k1 : (k : ℝ) ≤ N * (n * x) := Int.floor_le _
  have k2 : (N : ℝ) * (n * x) < k + 1 := Int.lt_floor_add_one _
  let s : ℝ := n * x - k * (1 / N)
  have Ns : N * s = N * (n * x) - k := by simp only [s]; field_simp
  have s1 : |s| < b := by
    have : N * s < N * (1 / N) := by rw [Ns, mul_div_cancel₀ _ N0.ne']; linarith
    have := lt_of_mul_lt_mul_left this N0.le
    have : 0 ≤ s := by by_contra q; push_neg at q; nlinarith
    rw [abs_of_nonneg this]; linarith
  have e : (n : ℝ) * (a x - a 1 * x) = a s - a 1 * s := by
    have c : a (n * x) = a s + k * a (1 / N) := by rw [← int, ← add]; congr 1; simp only [s]; ring
    rw [mul_sub, ← nat, c, aN]; simp only [s]; field_simp; ring
  have e' : n * |a x - a 1 * x| = |a s - a 1 * s| := by rw [← e, abs_mul, abs_of_pos n0]
  have : |a s - a 1 * s| ≤ M + |a 1| * b := calc
    _ ≤ |a s| + |a 1 * s| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; exact add_le_add (small s s1) (mul_le_mul_of_nonneg_left s1.le (abs_nonneg _))
  linarith

variable {R R' J : Type*}

/-- **All clocks agree.** Let the same changes shift the readings of two clocks, whose times come from their own overlaps, and let a small change leave each reading with a chance of more than `m` of
    being found again. Then the time that passes on the second clock is a fixed multiple of the time that passes on the first, for every change and from every reading on. -/
theorem agree {p : R → R → ℝ} {p' : R' → R' → ℝ} {m d m' d' : ℝ} {t : R → ℝ} {t' : R' → ℝ} (f : Ruler.Fits p m d t) (f' : Ruler.Fits p' m' d' t') {φ : ℝ → R → R} {φ' : ℝ → R' → R'} {a a' : ℝ → ℝ}
    (s : ∀ x r, t (φ x r) = t r + a x) (s' : ∀ x r, t' (φ' x r) = t' r + a' x) (add : ∀ x y, a (x + y) = a x + a y) (add' : ∀ x y, a' (x + y) = a' x + a' y)
    {b : ℝ} (b0 : 0 < b) (again : ∀ x, |x| < b → ∃ r, m < p (φ x r) r) (again' : ∀ x, |x| < b → ∃ r, m' < p' (φ' x r) r) (moves : ∃ x, a x ≠ 0) :
    ∃ k : ℝ, ∀ x r r', t' (φ' x r') - t' r' = k * (t (φ x r) - t r) := by
  have A := rate add b0 fun x hx => by obtain ⟨r, h⟩ := again x hx; rw [f.near, s, add_sub_cancel_left] at h; exact h.le
  have A' := rate add' b0 fun x hx => by obtain ⟨r, h⟩ := again' x hx; rw [f'.near, s', add_sub_cancel_left] at h; exact h.le
  obtain ⟨x₀, h₀⟩ := moves
  have a1 : a 1 ≠ 0 := fun e => h₀ (by rw [A, e, zero_mul])
  exact ⟨a' 1 / a 1, fun x r r' => by rw [s, s', add_sub_cancel_left, add_sub_cancel_left, A x, A' x, ← mul_assoc, div_mul_cancel₀ _ a1]⟩

/-- **They stay in step.** In a state of the universe that a change leaves as it is, the chance to find the first clock at `r` and then the second at `r'` is the same as the chance to find both at the later readings. -/
theorem in_step [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : R → J →ₗ[ℂ] J} {E' : R' → J →ₗ[ℂ] J} (V : J ≃ₗᵢ[ℂ] J) {φ : R → R} {φ' : R' → R'} (h : Takes E V.toLinearEquiv φ) (h' : Takes E' V.toLinearEquiv φ')
    {Ψ : J} (rest : V Ψ = Ψ) (r : R) (r' : R') : ‖E' (φ' r') (E (φ r) Ψ)‖ = ‖E' r' (E r Ψ)‖ := by
  have a := h r Ψ
  have b := h' r' (E r Ψ)
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, rest] at a b
  rw [← a, ← b, V.norm_map]

#print axioms rate
#print axioms agree
#print axioms in_step
end InStep
