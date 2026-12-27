import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Real Set Finset
namespace ArcEntropy

def center (x y : ℝ) := (x^2+x*y+y^2)/3
def loss (p c : ℝ) := p * (log p - log c) - p + c
def margin (x y : ℝ) := (y-x)^2/2 - loss (x^2) (center x y)

theorem pos (x y : ℝ) (hx : x ≠ 0) : 0 < center x y := by
  unfold center
  nlinarith [sq_nonneg (y+x/2),sq_pos_of_ne_zero hx]

theorem grade (x y : ℝ) (hx : x ≠ 0) :
    HasDerivAt (margin x) ((y-x)^3/(9*center x y)) y := by
  have p := pos x y hx
  have f : HasDerivAt (center x) ((x + 2*y)/3) y := by
    convert (((((hasDerivAt_id' y).const_mul x).const_add (x^2)).add
      ((hasDerivAt_id' y).pow 2)).div_const 3) using 1
    ring
  have h := (((((f.log p.ne').const_sub (log (x^2))).const_mul (x^2)).sub_const (x^2)).add f)
  convert ((((hasDerivAt_id' y).sub_const x).pow 2).div_const 2).sub h using 1
  field_simp
  unfold center
  ring

theorem pair (x y : ℝ) :
    loss (x^2) (center x y) ≤ (y-x)^2/2 := by
  by_cases hx : x=0
  · rw [hx]
    unfold loss center
    ring_nf
    nlinarith
  have hp : ∀ t, 0 < center x t := by
    intro t
    unfold center
    nlinarith [sq_nonneg (t+x/2),sq_pos_of_ne_zero hx]
  have g : ∀ t, HasDerivAt (margin x) ((t-x)^3/(9*center x t)) t :=
    fun t => grade x t hx
  have z : margin x x = 0 := by
    have e : center x x = x^2 := by unfold center; ring
    unfold margin
    rw [e]
    simp [loss]
  have c : Continuous (margin x) := continuous_iff_continuousAt.mpr
    (fun t => (g t).continuousAt)
  have k : margin x x ≤ margin x y := by
    rcases le_total x y with h|h
    · have mo := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
        c.continuousOn (fun t _ => (g t).hasDerivWithinAt) (by
          intro t ht
          have ht' : x ≤ t := interior_subset ht
          exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht') _) (by have := hp t; positivity))
      exact mo (left_mem_Ici) h h
    · have mo := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic x)
        c.continuousOn (fun t _ => (g t).hasDerivWithinAt) (by
          intro t ht
          have ht' : t ≤ x := (show t ∈ Iic x from interior_subset ht)
          have hh : (t-x)^3 ≤ 0 := by
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t-x)) (sub_nonpos.mpr ht')]
          exact div_nonpos_of_nonpos_of_nonneg hh (by have := hp t; positivity))
      exact mo h (right_mem_Iic) h
  rw [z] at k
  exact sub_nonneg.mp k

theorem pointwise (a b x : ℝ) (ha : 0 ≤ a) (lo : a ≤ x) (hi : x ≤ b) :
    loss (x^2) (center a b) ≤ (b-a)^2/2 := by
  have hab := lo.trans hi
  have c : ContinuousOn (center x) (Icc a b) := by unfold center; fun_prop
  have l : center x a ≤ center a b := by unfold center; nlinarith
  have h : center a b ≤ center x b := by unfold center; nlinarith
  obtain ⟨y,hy,hc⟩ := intermediate_value_Icc hab c (show center a b ∈
    Icc (center x a) (center x b) from ⟨l,h⟩)
  rw [← hc]
  have e : |y-x| ≤ b-a := by
    rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  exact (pair x y).trans (by linarith [sq_le_sq.mpr (e.trans (le_abs_self _))])

theorem nonnegative (p c : ℝ) (hp : 0 ≤ p) (hc : 0 < c) :
    0 ≤ loss p c := by
  rcases eq_or_lt_of_le hp with h | h
  · rw [← h]; simpa [loss] using hc.le
  have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hc h)) hp
  rw [log_div hc.ne' h.ne',mul_sub p (c / p),mul_div_cancel₀ _ h.ne'] at k
  unfold loss
  linarith

variable {S Y : Type*} [Fintype S] [Fintype Y]

/-- Jensen gap per outcome, including zero probabilities. -/
theorem oscillation (a b : ℝ) (w f : S → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hw : ∀ i, 0 ≤ w i) (wn : ∑ i, w i = 1)
    (h : ∀ i, f i ∈ Icc a b) :
    (∑ i, w i*(f i^2*log (f i^2))) -
    ((∑ i, w i*f i^2) * log (∑ i, w i*f i^2)) ≤ (b-a)^2/2 := by
  by_cases hb : b=0
  · have hx : ∀ i, f i = 0 := fun i => by linarith [(h i).1,(h i).2]
    simp [hx]
    positivity
  have cp : 0 < center a b := by
    have h' : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    unfold center
    positivity
  have z := nonnegative (∑ i, w i*f i^2) _ (sum_nonneg (fun i _ =>
    mul_nonneg (hw i) (sq_nonneg _))) cp
  have k := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (pointwise a b (f i) ha (h i).1 (h i).2) (hw i))
  unfold loss at k z
  simp_rw [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at k
  simp_rw [← mul_assoc,← sum_mul,wn,one_mul] at k
  simp_rw [← mul_assoc]
  linarith

variable {I : Type*} [Fintype I]
/-- Arbitrary outcome count. d is the coordinatewise absolute change of
    root probabilities along consecutive sections. -/
theorem ranges (r : Y → ℝ) (d : I → Y → ℝ) (step : I → ℝ) (L : ℝ)
    (hr : ∀ j, 0 ≤ r j) (cover : ∀ j, r j ≤ ∑ i, d i j)
    (hs : ∀ i, 0 ≤ step i) (bounds : ∀ i, ∑ j, (d i j)^2 ≤ (step i)^2)
    (budget : ∑ i, step i ≤ L) : ∑ j, (r j)^2 ≤ L^2 := by
  let m := √(∑ j, (r j)^2)
  have pm : 0 ≤ m := sqrt_nonneg _
  have hm : m^2 = ∑ j, (r j)^2 := sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have each (i : I) : ∑ j, r j * d i j ≤ m * step i := by
    have h := sum_mul_sq_le_sq_mul_sq univ r (d i)
    rw [← hm] at h
    have k := mul_le_mul_of_nonneg_left (bounds i) (sq_nonneg m)
    have t := h.trans k
    rw [← mul_pow] at t
    nlinarith [mul_nonneg pm (hs i)]
  have tot : m^2 ≤ m*L := by
    rw [hm]
    calc
      _ ≤ ∑ j, r j*(∑ i, d i j) := by
        simp_rw [pow_two]
        exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cover j) (hr j))
      _ = ∑ i, ∑ j, r j*d i j := by simp_rw [Finset.mul_sum]; rw [sum_comm]
      _ ≤ ∑ i, m*step i := sum_le_sum (fun i _ => each i)
      _ ≤ m*L := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left budget pm
  rw [← hm]
  nlinarith [sq_nonneg (m-L)]

/-- Shannon mutual information of an arbitrary fixed finite readout. -/
theorem readable (a b : Y → ℝ) (w : S → ℝ) (f : Y → S → ℝ) (L : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hw : ∀ i, 0 ≤ w i) (wn : ∑ i, w i = 1)
    (h : ∀ j i, f j i ∈ Icc (a j) (b j))
    (r : ∑ j, (b j-a j)^2 ≤ L^2) :
    (∑ j, ((∑ i, w i*(f j i^2*log (f j i^2))) -
    ((∑ i, w i*f j i^2) * log (∑ i, w i*f j i^2)))) ≤ L^2/2 := by
  have c := sum_le_sum (s:=univ) (fun j _ =>
    oscillation (a j) (b j) w (f j) (ha j) (hab j) hw wn (h j))
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul] at c
  exact c.trans (by linarith)

#print axioms ranges
#print axioms readable


#print axioms pos
#print axioms grade
#print axioms pair
#print axioms pointwise
#print axioms nonnegative
#print axioms oscillation
end ArcEntropy
