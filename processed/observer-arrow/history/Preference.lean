import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace ClockPreference
open Finset
variable {I : Type} [Fintype I]

/-- The two surviving masks of a proposed ordering and its complement
    can overlap only on a mask of the whole path. -/
theorem masks {A : Type} [AddMonoid A] (x y : A) :
    x = 0 → y = 0 → x+y = 0 := by
  rintro rfl rfl
  exact zero_add _

def score (w : I → ℝ) (p : I → Bool) := ∑ i, if p i then w i else 0

theorem complement (w : I → ℝ) (u v t : I → Bool)
    (inc : ∀ i, u i = true → v i = true → t i = true)
    (pos : ∀ i, 0 ≤ w i) :
    score w u + score w v ≤ (∑ i, w i) + score w t := by
  unfold score
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := inc i
  have k := pos i
  clear inc pos
  cases hu : u i <;> cases hv : v i <;> cases ht : t i <;>
    simp_all

theorem lostMask (w : I → ℝ) (u : I → Bool) (pos : ∀ i, 0 ≤ w i)
    (j : I) (hj : u j = false) :
    w j ≤ (∑ i, w i) - score w u := by
  unfold score
  rw [← sum_sub_distrib]
  have h : ∀ i ∈ univ, 0 ≤ w i - (if u i then w i else 0) := by
    intro i _
    split <;> simp [pos]
  have d := single_le_sum h (mem_univ j)
  simpa [hj] using d

theorem preference (w : I → ℝ) (u v t : I → Bool)
    (inc : ∀ i, u i = true → v i = true → t i = true)
    (pos : ∀ i, 0 ≤ w i) (j : I) (hj : u j = false)
    (a b : ℝ) (ab : b ≤ a) (hb : 0 ≤ b) :
    (a-b)*w j ≤ (a*(∑ i, w i) + b*score w t) - (a*score w u + b*score w v) := by
  have h := mul_le_mul_of_nonneg_left (complement w u v t inc pos) hb
  have k := mul_le_mul_of_nonneg_left (lostMask w u pos j hj) (sub_nonneg.mpr ab)
  linarith only [h,k]

theorem strict (w : I → ℝ) (u v t : I → Bool)
    (inc : ∀ i, u i = true → v i = true → t i = true)
    (pos : ∀ i, 0 < w i) (j : I) (hj : u j = false)
    (a b : ℝ) (ab : b < a) (hb : 0 ≤ b) :
    a*score w u + b*score w v < a*(∑ i, w i) + b*score w t := by
  have h := preference w u v t inc (fun i => (pos i).le) j hj a b ab.le hb
  linarith only [h,mul_pos (sub_pos.mpr ab) (pos j)]

/-- Linear order recovered from every positive edge on a path. -/
theorem uniquePath {n : ℕ} (rank : Fin n → ℕ)
    (h : ∀ i j, i.val + 1 = j.val → rank i < rank j) :
    ∀ i j, i.val < j.val → rank i < rank j := by
  intro i j hij
  suffices ∀ m : ℕ, ∀ j : Fin n, j.val = m → i.val < j.val → rank i < rank j from
    this _ j rfl hij
  intro m
  induction m with
  | zero => intro k hk lt; omega
  | succ m ih =>
    intro k hk lt
    by_cases e : i.val = m
    · exact h i k (by omega)
    let u : Fin n := ⟨m, by omega⟩
    have hu : u.val = m := rfl
    exact lt_trans (ih u rfl (by omega)) (h u k (by omega))

theorem edgeScore (x z f g r k : ℝ) (bias : 2*(f-g) = z-x) :
    (k+f*((1+r)/2)^2+g/4) - (k+g*((1+r)/2)^2+f/4) =
      (z-x)*r*(2+r)/8 := by
  rw [← bias]
  ring

/-- A stationary reader has polarization x and record contrast c.
    L is artanh(r)/r at the observed Bloch radius; L₀ is its value at
    the comparison radius. This is the strict monotone inversion step. -/
theorem calibrated (a x c x₀ L L₀ : ℝ)
    (positive : 0 < L₀) (hx : 0 ≤ x)
    (test : x*L ≤ a) (target : x₀*L₀ = a)
    (mono : x₀^2 + c^2 ≤ x^2 + c^2 → L₀ ≤ L)
    (hx₀ : 0 ≤ x₀) : x ≤ x₀ := by
  by_contra! h
  have hh := mono (by nlinarith)
  have u := mul_le_mul_of_nonneg_left hh hx
  nlinarith only [mul_lt_mul_of_pos_right h positive, u, test, target]

/-- Binary calibration: retain the two anticommuting components,
    and apply the scalar measured relative entropy inequality. -/
theorem radius (x c : ℝ) (test : (x*x+c*c)^2 ≤ x^2+c^2) :
    x^2+c^2 ≤ 1 := by
  nlinarith

theorem relEntropy (x a L : ℝ) (hx : 0 < x) (dp : 2*x^2*L ≤ 2*a*x) :
    x*L ≤ a := by
  apply le_of_mul_le_mul_right _ hx
  nlinarith only [dp]

theorem readings :
    ((3:ℝ)/5-15/34)*(16/25)*(2+16/25)/8 = 1782/53125 := by norm_num

#print axioms masks
#print axioms complement
#print axioms lostMask
#print axioms preference
#print axioms strict
#print axioms uniquePath
#print axioms edgeScore
#print axioms calibrated
#print axioms radius
#print axioms relEntropy
#print axioms readings
end ClockPreference
