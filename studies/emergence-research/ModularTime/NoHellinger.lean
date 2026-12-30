import ModularTime.NoSecondOrder

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {v : ι → G} {J : H →ₗ[ℂ] G} {W : H →ₗᵢ[ℂ] G}
  {K κ : ℝ} {x : H} {y : G}

namespace Comparison
variable (p : Comparison u v J W K κ) (s : Start J W κ x y)
include p s

omit p s in
private lemma lastRoot {a b c K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (m : ℕ) (r : c ≤ (2:ℝ)^m * a) (q : |b^2-a^2| ≤ K) :
    (b-a)^2 ≤ (4:ℝ)^m * (K/c)^2 := by
  have y : |b-a| ≤ 2^m * (K/c) := by
    rw [← mul_div_assoc,le_div_iff₀ hc]
    have m1 := mul_le_mul_of_nonneg_left
      (show c ≤ (2:ℝ)^m*(b+a) by linarith [mul_nonneg (show 0 ≤ (2:ℝ)^m by positivity) hb])
      (abs_nonneg (b-a))
    rw [show b^2-a^2 = (b-a)*(b+a) by ring,abs_mul,abs_of_nonneg (add_nonneg hb ha)] at q
    linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ (2:ℝ)^m by positivity)]
  have h := pow_le_pow_left₀ (abs_nonneg _) y 2
  rwa [sq_abs,mul_pow,← pow_mul, Nat.mul_comm, pow_mul,show (2:ℝ)^2=4 by ring] at h

omit p s in
private lemma count (n : ℕ) : (n:ℝ) ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_add_one,pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]

/-- One complete segment under an arbitrary policy. m is the length
    planned if every answer remains no. Both bounds hold simultaneously. -/
theorem both (l : List ι) {c : ℝ} (hc : 0 < c)
    (survival : c ≤ (2:ℝ)^l.length * ‖path u l x‖) :
    hellinger u v l x y ≤ 2*((2+K)*κ)^2 ∧
    hellinger u v l x y ≤ (4:ℝ)^l.length * κ^4 *
      (2*(2+K)^2+(7+9*K+2*K^2)^2+((8+18*K+5*K^2)/c)^2) := by
  refine ⟨p.long s l,?_⟩
  have d := count l.length
  have n : (l.length:ℝ) ≤ 4^l.length :=
    d.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  rcases le_total (l.length*κ) 1 with m|m
  · have a := p.remaining s l m
    have b := lastRoot (norm_nonneg _) (norm_nonneg _) hc _ survival a
    have yy := mul_le_mul_of_nonneg_right n (sq_nonneg ((7+9*K+2*K^2)*κ^2))
    have e : 0 ≤ 4^l.length*κ^4*(2*(2+K)^2) := by positivity
    have j := p.outputs s l m
    rw [show ((8+18*K+5*K^2)*κ^2/c)^2 = ((8+18*K+5*K^2)/c)^2*κ^4 by ring] at b
    linarith only [hellingerBound u v l x y,j,yy,e,b]
  · have k := p.pos
    have q := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (m.trans (mul_le_mul_of_nonneg_right d k)) 2)
    rw [one_pow,mul_pow,← pow_mul, Nat.mul_comm, pow_mul,show (2:ℝ)^2=4 by ring] at q
    have h := mul_le_mul_of_nonneg_right q (show 0 ≤ 2*((2+K)*κ)^2 by positivity)
    have a : 0 ≤ 4^l.length*κ^4*((7+9*K+2*K^2)^2+((8+18*K+5*K^2)/c)^2) := by positivity
    linarith only [a,h,p.long s l]

end Comparison

end ModularTime.Depth

