import ModularTime.Frequency
import Mathlib.Analysis.Calculus.MeanValue

/-! Subtract the actual cosine average twice from the endpoint average.
A bound on the second derivative gives a quadratic penalty in the
mean distance of a date from the endpoints. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
noncomputable section
variable {T : Type} [Fintype T] {A : Dates T}

def sym (f : ℝ → ℝ) (a t : ℝ) := (f (t+a)+f (t-a))/2
def average (A : Dates T) (f : ℝ → ℝ) (n : ℝ) :=
  ∀ t, ∑ i, A.w i * sym f (A.y i) t = n

theorem sym_diff (f g : ℝ → ℝ) (d : ∀ t, HasDerivAt f (g t) t) (a t : ℝ) :
    HasDerivAt (sym f a) (sym g a t) t :=
  ((HasDerivAt.comp_add_const t a (d _)).add (HasDerivAt.comp_sub_const t a (d _))).div_const _

theorem average_der {n : ℝ} (f g : ℝ → ℝ) (d : ∀ t, HasDerivAt f (g t) t)
    (h : average A f n) : average A g 0 := by
  intro t
  have k : HasDerivAt (fun z => ∑ i, A.w i * sym f (A.y i) z)
      (∑ i, A.w i * sym g (A.y i) t) t :=
    HasDerivAt.fun_sum (fun i _ => (sym_diff f g d (A.y i) t).const_mul (A.w i))
  have e : (fun z => ∑ i, A.w i * sym f (A.y i) z) = fun _ => n := funext h
  rw [e] at k
  exact k.unique (hasDerivAt_const t n)

theorem average_sym {n : ℝ} (f : ℝ → ℝ) (h : average A f n) (a : ℝ) :
    average A (sym f a) n := by
  intro t
  have step (i : T) : A.w i * sym (sym f a) (A.y i) t =
      (A.w i * sym f (A.y i) (t+a)+A.w i * sym f (A.y i) (t-a))/2 := by
    unfold sym
    ring_nf
  simp_rw [step]
  rw [← sum_div,sum_add_distrib,h _,h _]
  ring

theorem average_error {n M : ℝ} (f g : ℝ → ℝ) (d : ∀ t, HasDerivAt f (g t) t)
    (h : average A f n) (m : ∀ t, |g t| ≤ M) (t : ℝ) :
    |sym f (π/2) t - n| ≤ M*A.slack := by
  have z (x y : ℝ) : |f x-f y| ≤ M * |x-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := g) (fun u _ => (d u).hasDerivWithinAt)
      (fun u _ => by simpa only [Real.norm_eq_abs] using m u)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  have a (i) : |sym f (π/2) t - sym f (A.y i) t| ≤ M*(π/2-A.y i) := by
    have u := z (t+π/2) (t+A.y i)
    have v := z (t-π/2) (t-A.y i)
    rw [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr (A.hi i))] at u
    rw [sub_sub_sub_cancel_left,abs_sub_comm (A.y i) (π/2),abs_of_nonneg (sub_nonneg.mpr (A.hi i))] at v
    unfold sym
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp u).1,(abs_le.mp u).2,(abs_le.mp v).1,(abs_le.mp v).2]
  have q : sym f (π/2) t - n = ∑ i, A.w i * (sym f (π/2) t - sym f (A.y i) t) := by
    simp only [mul_sub,sum_sub_distrib,A.average,h t]
  rw [q,Dates.slack,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_pos (A.pos _),mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (a i) (A.pos i).le

theorem twice_averaged {n M : ℝ} (f g j : ℝ → ℝ)
    (d : ∀ t, HasDerivAt f (g t) t) (dd : ∀ t, HasDerivAt g (j t) t)
    (h : average A f n) (m : ∀ t, |j t| ≤ M) (pos : ∀ t, 0 ≤ f t) :
    f 0 ≤ 2*n + 2*M*A.slack^2 := by
  have p (t : ℝ) : |sym g (π/2) t| ≤ M*A.slack := by
    simpa only [sub_zero] using average_error g j dd (average_der f g d h) m t
  have z := (le_abs_self _).trans
    (average_error (sym f (π/2)) (sym g (π/2)) (sym_diff f g d _)
      (average_sym f h _) p 0)
  unfold sym at z
  rw [zero_add, zero_sub, sub_self,neg_add_cancel] at z
  linarith only [z,pos (π/2+π/2),pos (-(π/2)-π/2)]

end
end ModularTime.Mixed
