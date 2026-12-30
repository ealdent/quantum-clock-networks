import ModularTime.NoOutcome

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open Finset

def pass {α : Type*} [Fintype α] (a p : α → ℝ) := ∑ i, a i^2 * p i
def gap (p q : ℝ) := 2-2*(√p*√q+√(1-p)*√(1-q))

variable {α : Type*} [Fintype α] {a b p q : α → ℝ}

theorem flip (a : α → ℝ) (ha : (∑ i, a i^2) = 1) (p : α → ℝ) :
    1-pass a p = pass a (fun i => 1-p i) := by
  simp only [pass,mul_sub,mul_one,sum_sub_distrib,ha]

theorem valid (a : α → ℝ) (ha : (∑ i, a i^2) = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) : pass a p ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hp i).1)
  · rw [← sub_nonneg,flip a ha]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hp i).2))

private theorem affinity (a b : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, (a i*b i)*(√(p i)*√(q i))) ≤ √(pass a p)*√(pass b q) := by
  have h := sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i*√(p i)) (fun i => b i*√(q i))
  simp only [mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hq _)] at h
  have z (x y : α → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ pass y x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hx i))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (z _ _ hp),Real.sq_sqrt (z _ _ hq)]
  simp_rw [show ∀ i, a i*b i*(√(p i)*√(q i)) = a i*√(p i)*(b i*√(q i)) from fun _ => by ring]
  exact h

theorem join (a b p q : α → ℝ) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (ha : (∑ i, a i^2) = 1) (hb : (∑ i, b i^2) = 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    {D : ℝ} (hd : 0 ≤ D) (pay : ∀ i, gap (p i) (q i) ≤ D) :
    gap (pass a p) (pass b q) ≤ (∑ i, (b i-a i)^2) + D := by
  have h := affinity a b (fun i => (hp i).1) (fun i => (hq i).1)
  have r := affinity a b (p := fun i => 1-p i) (q := fun i => 1-q i)
    (fun i => sub_nonneg.mpr (hp i).2) (fun i => sub_nonneg.mpr (hq i).2)
  have k : (∑ i, a i*b i) ≤ 1 := by
    have m := sum_mul_sq_le_sq_mul_sq Finset.univ a b
    rw [ha,hb] at m
    nlinarith
  have t : (∑ i, a i*b i*gap (p i) (q i)) ≤ D := by
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (pay i)
      (mul_nonneg (na i) (nb i)))).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left hd k
  have e : (∑ i, (b i-a i)^2) = 2-2*∑ i, a i*b i := by
    simp_rw [show ∀ i, (b i-a i)^2 = a i^2+b i^2-2*(a i*b i) from fun _ => by ring]
    rw [sum_sub_distrib,sum_add_distrib,ha,hb,← mul_sum]; ring
  have id (i : α) : a i*b i*gap (p i) (q i) =
      2*(a i*b i) - 2*((a i*b i)*(√(p i)*√(q i))) -
      2*((a i*b i)*(√(1-p i)*√(1-q i))) := by unfold gap; ring
  simp_rw [id] at t
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at t
  rw [gap,flip a ha,flip b hb,e]
  linarith only [t,h,r]

end ModularTime.Depth

