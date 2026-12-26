import Formal.ClockInvariantGuess

/-!
A uniform d-label clock moving on K occupied energies has
single-shot success at most K/d. Count energies, including
any degeneracy just once. The readout is arbitrary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable {K : Type} [Fintype K]
variable (Q : Meter d X) (t : ZMod d)

theorem cross_bound (u v : X → ℂ) :
    2*(Q.effect t u v).re ≤ (Q.effect t u u).re + (Q.effect t v v).re := by
  have k := Q.nonneg t (fun x => 1*u x+(-1)*v x)
  rw [Q.left,Q.linear,Q.linear,← Q.adjoint t u v] at k
  simp only [map_one,map_neg,one_mul,neg_mul,Complex.add_re,Complex.neg_re,Complex.conj_re] at k
  linarith

theorem coherent_bound (f : K → X → ℂ) :
    (Q.effect t (fun x => ∑ i, f i x) (fun x => ∑ i, f i x)).re ≤
      Fintype.card K * ∑ i, (Q.effect t (f i) (f i)).re := by
  have k := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => cross_bound Q t (f i) (f j)
  have h := effect_sum Q t f (fun _ => 1) (fun _ => 1)
  unfold expand at h
  simp only [map_one,one_mul] at h
  rw [h]
  simp only [Complex.re_sum]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at k
  linarith

theorem rotated_bound (f : K → X → ℂ) (r : K → ℝ) (τ : ℝ) :
    (Q.effect t (run f r (fun _ => 1) τ) (run f r (fun _ => 1) τ)).re ≤
      Fintype.card K * ∑ i, (Q.effect t (f i) (f i)).re := by
  let w := fun i x => rotation (-r i) τ*f i x
  have a (i) : Q.effect t (w i) (w i) = Q.effect t (f i) (f i) := by
    unfold w
    rw [Q.scaled,← Q.adjoint,Q.scaled,map_mul,Q.adjoint,← mul_assoc,rotation_unit,one_mul]
  have p := coherent_bound Q t w
  simp only [a] at p
  simpa only [run,expand,one_mul] using p

theorem resolution (f : K → X → ℂ) (r : K → ℝ) (p : ∑ i, weight (f i) = 1)
    (τ : ZMod d → ℝ) :
    correct Q (fun j => run f r (fun _ => 1) (τ j)) ≤ (Fintype.card K:ℝ)/d := by
  have g := sum_le_sum (s:=univ) fun j _ => rotated_bound Q j f r (τ j)
  rw [← mul_sum,sum_comm (f:=fun j i => (Q.effect j (f i) (f i)).re)] at g
  simp only [← Complex.re_sum,Q.total,dot_self,Complex.ofReal_re,p,mul_one] at g
  rw [Complex.re_sum] at g
  exact div_le_div_of_nonneg_right g (Nat.cast_nonneg _)

theorem needed (f : K → X → ℂ) (r : K → ℝ) (p : ∑ i, weight (f i) = 1)
    (τ : ZMod d → ℝ)
    (k : correct Q (fun j => run f r (fun _ => 1) (τ j)) = 1) :
    d ≤ Fintype.card K := by
  have h := resolution Q f r p τ
  rw [k,one_le_div (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))] at h
  exact_mod_cast h

end ClockNetwork.Register
