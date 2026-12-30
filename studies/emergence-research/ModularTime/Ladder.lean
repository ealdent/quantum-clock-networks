import ModularTime.Grid
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A sharp norm comparison with a quantitative stability term. -/
namespace ModularTime
open Finset
noncomputable section
variable {J : Type*} [Fintype J]

def mass (a : J → ℝ) := ∑ i, (a i) ^ 2
def overlap (a b : J → ℝ) := ∑ i, a i * b i
def residual (a b : J → ℝ) :=
  ∑ i, (a i - overlap a b / mass b * b i) ^ 2

theorem residual_nonneg (a b : J → ℝ) : 0 ≤ residual a b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem factor {a b : J → ℝ} (h : residual a b = 0) :
    ∀ i, a i = overlap a b / mass b * b i := by
  intro i
  have p := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg
    (a i - overlap a b / mass b * b i))).mp h i (mem_univ i)
  nlinarith only [p, sq_nonneg (a i - overlap a b / mass b * b i)]

theorem projection (a b : J → ℝ) (hb : 0 < mass b) :
    (mass a - residual a b) * mass b = overlap a b ^ 2 := by
  let c := overlap a b / mass b
  have expand : residual a b = mass a - 2*c * overlap a b + c^2 * mass b := by
    unfold residual mass overlap
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold c overlap mass
    ring
  rw [expand]
  have hc : c * mass b = overlap a b := div_mul_cancel₀ _ hb.ne'
  calc
    _ = 2 * (c * mass b) * overlap a b - (c * mass b)^2 := by ring
    _ = _ := by rw [hc]; ring

theorem compare (a b : J → ℝ)
    (h : ∀ i j, 0 ≤ (b i-b j) * (a i*b j-a j*b i)) :
    (∑ i, a i) * mass b ≤ (∑ i, b i) * overlap a b := by
  have pair (i j : J) : a i * b j^2 + a j * b i^2 ≤
      b j * (a i*b i) + b i * (a j*b j) := by linarith [h i j]
  have t := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => pair i j))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at t
  unfold mass overlap
  linarith

theorem ladder (a b : J → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : 0 < mass b) (h : ∀ i j, 0 ≤ (b i-b j) * (a i*b j-a j*b i)) :
    (∑ i, a i)^2 * mass b ≤ (∑ i, b i)^2 * (mass a - residual a b) := by
  have u := pow_le_pow_left₀ (mul_nonneg (sum_nonneg fun i _ => ha i) hb.le)
    (compare a b h) 2
  rw [mul_pow, mul_pow, ← projection a b hb] at u
  exact le_of_mul_le_mul_right (by nlinarith only [u]) hb

variable {n : ℕ}
def teeth (n : ℕ) (r : ℝ) (i : Fin n) : ℝ := r^i.val

/-- Sort the amplitudes in a rank column, in any order satisfying the
geometric separation. Padding by zero at the end is allowed. -/
def Spaced (a : Fin n → ℝ) (r : ℝ) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j → a (e j) ≤ a (e i) * r^(j.val-i.val)

theorem mass_teeth (hn : 0 < n) (r : ℝ) : 0 < mass (teeth n r) := by
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0,hn⟩, mem_univ _, ?_⟩
  simp [teeth]

theorem ordered_ratio {a : Fin n → ℝ} {r : ℝ} {e : Equiv.Perm (Fin n)}
    (hr : 0 ≤ r) (h1 : r ≤ 1) (h : Spaced a r e) (i j : Fin n) :
    0 ≤ (teeth n r i - teeth n r j) *
      ((a ∘ e) i * teeth n r j - (a ∘ e) j * teeth n r i) := by
  have forward (k l : Fin n) (u : k ≤ l) :
      0 ≤ (teeth n r k - teeth n r l) *
        ((a ∘ e) k * teeth n r l - (a ∘ e) l * teeth n r k) := by
    refine mul_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hr h1 u)) (sub_nonneg.mpr ?_)
    calc
      _ ≤ a (e k) * r ^ (l.val - k.val) * r ^ k.val :=
        mul_le_mul_of_nonneg_right (h k l u) (pow_nonneg hr _)
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel u]; rfl
  rcases le_total i j with u | u
  · exact forward i j u
  · rw [← neg_sub (teeth n r j), ← neg_sub ((a ∘ e) j * teeth n r i), neg_mul_neg]
    exact forward j i u

theorem spaced_bound {a : Fin n → ℝ} {r : ℝ} {e : Equiv.Perm (Fin n)}
    (hn : 0 < n) (hr : 0 ≤ r) (h1 : r ≤ 1) (ha : ∀ i, 0 ≤ a i) (h : Spaced a r e) :
    (∑ i, a i)^2 * mass (teeth n r) ≤
      (∑ i, teeth n r i)^2 * (mass a - residual (a ∘ e) (teeth n r)) := by
  have u := ladder (a ∘ e) (teeth n r) (fun i => ha (e i)) (mass_teeth hn r)
    (ordered_ratio hr h1 h)
  have v : mass (a ∘ e) = mass a := Equiv.sum_comp e (fun i => a i ^ 2)
  rwa [v, show (∑ i, (a ∘ e) i) = ∑ i, a i from Equiv.sum_comp e a] at u

end
end ModularTime
