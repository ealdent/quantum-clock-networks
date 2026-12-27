import Frontiers.signal_information.VonNeumann
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite spectral proof of measurement monotonicity, part 1.
Compare the two relative entropies by integrating a quadratic
variational bound. Zero eigenvalues require support, never a positive
spectral gap. The reference weights need not sum to one. -/
namespace SignalRead
open Set Finset
noncomputable section

def rel (x y : ℝ) := x * (Real.log x - Real.log y)

def den (x y t : ℝ) := (1-t)*y + t*x

def rate (x y t : ℝ) := (x-y)^2 / den x y t

def curve (x y t : ℝ) := x * Real.log (den x y t) - t*(x-y)

theorem den_pos {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y)
    (ht : t ∈ Ioo (0:ℝ) 1) : 0 < den x y t := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  unfold den
  rcases lt_or_eq_of_le hx with p|p
  · exact add_pos_of_nonneg_of_pos (mul_nonneg b.le hy) (mul_pos a p)
  · exact add_pos_of_pos_of_nonneg (mul_pos b (hy.lt_of_ne (p ▸ h))) (mul_nonneg a.le hx)

theorem curve_diff (x y : ℝ) : curve x y 1 - curve x y 0 = rel x y - x + y := by
  simp [curve,rel,den]; ring

theorem curve_cont {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (supp : y = 0 → w*x = 0) :
    ContinuousOn (fun t => w * curve x y t) (Icc 0 1) := by
  by_cases h : w*x = 0
  · simp only [curve,mul_sub,← mul_assoc,h,zero_mul,zero_sub]
    fun_prop
  have a : 0 < x := hx.lt_of_ne fun e => h (by rw [← e,mul_zero])
  have b : 0 < y := hy.lt_of_ne fun e => h (supp e.symm)
  have c : ContinuousOn (fun t => den x y t) (Icc 0 1) := by unfold den; fun_prop
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub
  · apply ContinuousOn.mul continuousOn_const
    apply c.log
    intro t ht
    apply ne_of_gt
    unfold den
    rcases ht.1.eq_or_lt with p|p
    · rw [← p]; simpa
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hy) (mul_pos p a)
  · fun_prop

theorem curve_deriv {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (curve x y) ((1-t) * rate x y t) t := by
  by_cases eq : x = y
  · subst y
    have e (s : ℝ) : den x x s = x := by unfold den; ring
    unfold curve
    simpa only [rate,e,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0), zero_div,
      mul_zero,sub_zero] using hasDerivAt_const t (x * Real.log x)
  have d : HasDerivAt (den x y) (x-y) t := by
    have q := ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const y).add
        ((hasDerivAt_id' t).mul_const x))
    rw [show x-y = (0-1)*y+1*x by ring]
    exact q
  have pos := den_pos hx hy eq ht
  have e := ((d.log pos.ne').const_mul x).sub ((hasDerivAt_id' t).mul_const (x-y))
  convert e using 1
  unfold rate
  field_simp
  unfold den
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The scalar part is reusable for any finite stochastic comparison
satisfying the displayed quadratic bounds. -/
theorem compare (x y w : I → ℝ) (a b : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, y i = 0 → w i*x i = 0)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hs' : ∀ j, b j = 0 → a j = 0)
    (sa : ∑ i, w i*x i = ∑ j, a j) (sb : ∑ i, w i*y i = ∑ j, b j)
    (bound : ∀ t ∈ Ioo (0:ℝ) 1, (∑ j, rate (a j) (b j) t) ≤
      ∑ i, w i * rate (x i) (y i) t) :
    (∑ j, rel (a j) (b j)) ≤ ∑ i, w i * rel (x i) (y i) := by
  let f := fun t => (∑ i, w i * curve (x i) (y i) t) - ∑ j, curve (a j) (b j) t
  have c : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact continuousOn_finset_sum _ (fun i _ => curve_cont (hx i) (hy i) (hs i))
    · apply continuousOn_finset_sum
      intro j _
      simpa only [one_mul] using curve_cont (w:=1) (ha j) (hb j) (fun e => by rw [hs' j e,mul_zero])
  have d {t} (ht : t ∈ interior (Icc (0:ℝ) 1)) : ∃ r, HasDerivAt f r t ∧ 0 ≤ r := by
    rw [interior_Icc] at ht
    have h₁ := HasDerivAt.sum (u := univ) fun i _ =>
      (curve_deriv (hx i) (hy i) ht).const_mul (w i)
    have h₂ := HasDerivAt.sum (u := univ) fun j _ => curve_deriv (ha j) (hb j) ht
    have bnd := mul_le_mul_of_nonneg_left (bound t ht) (sub_nonneg.mpr ht.2.le)
    refine ⟨(∑ i, w i * ((1-t)*rate (x i) (y i) t)) - ∑ j, (1-t)*rate (a j) (b j) t,
      ?_,sub_nonneg.mpr ?_⟩
    · convert h₁.sub h₂ using 1
      ext
      simp only [f,Pi.sub_apply,Finset.sum_apply]
    · simpa only [mul_sum,mul_left_comm (1-t)] using bnd
  have m := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1) c
    (fun _ ht => (d ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun _ ht => (d ht).choose_spec.1.deriv.symm ▸ (d ht).choose_spec.2)
  have q := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have e : ∑ i, w i * (curve (x i) (y i) 1 - curve (x i) (y i) 0) ≥
      ∑ j, (curve (a j) (b j) 1 - curve (a j) (b j) 0) := by
    simp only [mul_sub,sum_sub_distrib]
    unfold f at q
    linarith
  simp only [curve_diff,mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,sa,sb] at e
  linarith

end
end SignalRead
