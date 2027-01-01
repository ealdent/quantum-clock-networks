import TorusCanonicalTrialsBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Bernoulli exponential moment and its exact product factorization -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}

/-- The logarithm of the centered Bernoulli exponential moment has curvature
at most 1/4. This argument also covers u = 0 and u = 1. -/
theorem bernoulli_exp {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (t : ℝ) :
    (1-u+u*Real.exp t)*Real.exp (-(u*t)) ≤ Real.exp (t^2/8) := by
  let b (x : ℝ) := 1-u+u*Real.exp x
  let f (x : ℝ) := Real.log (b x) - u*x - x^2/8
  let g (x : ℝ) := u*Real.exp x / b x - u - x/4
  have hb (x : ℝ) : 0 < b x := by
    rcases hu.eq_or_lt with h|h
    · simp [b,← h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu') (mul_pos h (Real.exp_pos _))
  have db (x : ℝ) : HasDerivAt b (u*Real.exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul u).const_add _
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    have dx := hasDerivAt_id' x
    convert (((db x).log (hb x).ne').sub (dx.const_mul u)).sub ((dx.pow 2).div_const 8)
      using 1
    simp [g]
    ring
  have hg : Antitone g := by
    have dg (x : ℝ) : HasDerivAt g
        ((u*Real.exp x*b x - u*Real.exp x*(u*Real.exp x))/(b x)^2 - 1/4) x := by
      exact ((((Real.hasDerivAt_exp x).const_mul u).div (db x) (hb x).ne').sub_const u).sub
        ((hasDerivAt_id' x).div_const 4)
    refine antitone_of_hasDerivAt_nonpos dg fun x => ?_
    apply sub_nonpos.mpr
    rw [div_le_iff₀ (sq_pos_of_pos (hb x))]
    linarith only [sq_nonneg (b x - 2*(u*Real.exp x))]
  have hg0 : g 0 = 0 := by simp [g,b]
  have hf : Differentiable ℝ f := fun x => (df x).differentiableAt
  have ht : f t ≤ f 0 := by
    rcases le_total 0 t with h|h
    · have hdec : AntitoneOn f (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn
          hf.differentiableOn fun x hx => ?_
        rw [(df x).deriv]
        exact (hg (show 0 ≤ x from interior_subset hx)).trans_eq hg0
      exact hdec (Set.left_mem_Ici) h h
    · have hinc : MonotoneOn f (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic _) hf.continuous.continuousOn
          hf.differentiableOn fun x hx => ?_
        rw [(df x).deriv,← hg0]
        exact hg (show x ∈ Set.Iic (0:ℝ) from interior_subset hx)
      exact hinc h Set.right_mem_Iic h
  have hf0 : f 0 = 0 := by simp [f,b]
  rw [hf0] at ht
  change b t * _ ≤ _
  rw [← Real.exp_log (hb t), ← Real.exp_add, Real.exp_le_exp]
  unfold f at ht
  linarith only [ht]

variable [Fintype ι]

/-- The exponential moment of a centered single-outcome count. -/
theorem count_exp (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (i : ι) (t : ℝ) :
    ∑ k, p k * Real.exp (t * ((if k = i then (1:ℝ) else 0) - p i)) ≤
      Real.exp (t^2/8) := by
  have hi : p i ≤ 1 := (Finset.single_le_sum (f:=p) (fun k _ => hp k)
    (Finset.mem_univ i)).trans_eq h1
  refine le_trans (le_of_eq ?_) (bernoulli_exp (hp i) hi t)
  have he (k : ι) :
      p k * Real.exp (t * ((if k = i then (1:ℝ) else 0) - p i)) =
        (p k + if k = i then p i*(Real.exp t - 1) else 0) * Real.exp (-(p i*t)) := by
    by_cases h : k = i
    · subst k
      rw [if_pos rfl, if_pos rfl, show t*(1-p i) = t + -(p i*t) by ring,Real.exp_add]
      ring
    rw [if_neg h,if_neg h,add_zero,show t*(0-p i) = -(p i*t) by ring]
  simp_rw [he]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, h1, Fintype.sum_ite_eq']
  ring

/-- Independence gives a bound for the centered sum over the whole record. -/
theorem empirical_exp (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < n) (i : ι) (t : ℝ) :
    ∑ a : Record ι n, weight p a * Real.exp (t*(n:ℝ)*(empirical a i-p i)) ≤
      Real.exp ((n:ℝ)*(t^2/8)) := by
  let f (k : ι) := Real.exp (t*((if k = i then (1:ℝ) else 0) - p i))
  have ha (a : Record ι n) : Real.exp (t*(n:ℝ)*(empirical a i-p i)) =
      ∏ j, f (a j) := by
    unfold f
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,empirical_eq]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    congr 1
    field_simp
  simp_rw [ha]
  rw [factor p (fun _ : Fin n => f),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j) (Real.exp_pos _).le) (count_exp hp h1 i t) _

#print axioms bernoulli_exp
#print axioms count_exp
#print axioms empirical_exp
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials
