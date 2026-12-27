import Formal.ClockContrast

/-!
Turn the sum over possible pairs of readings into a square of a
geometric series. The diagonal and the additional free state are
explicit. Neither can be dropped from finite-size probabilities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

open scoped ComplexConjugate
open Circle

theorem square (n : ℕ) (F : ℕ → ℕ → ℂ)
    (h : ∀ i j, i < n → j < n → F i j = F j i) :
    (∑ j ∈ range n, ∑ i ∈ range n, F i j) =
      2 * (∑ j ∈ range n, ∑ i ∈ range j, F i j) + ∑ i ∈ range n, F i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun j => ∑ i ∈ range j, F i j),
      sum_range_succ (fun i => F i i)]
    simp only [sum_range_succ,sum_add_distrib]
    rw [ih (fun i j a b => h i j (by omega) (by omega)),
      show ∑ j ∈ range n, F n j = ∑ j ∈ range n, F j n from
        sum_congr rfl fun j m => h n j (by omega) (by have := mem_range.mp m; omega)]
    ring

def rim (n : ℕ) (z : ℂ) := ∑ j ∈ range n, oscillate z j (n-1-j)
def sweep (n : ℕ) (z : ℂ) := ∑ i ∈ range n, z^i

variable {z : ℂ}

theorem rim_bound (h : Complex.normSq z = 1) (n : ℕ) : ‖rim n z‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp only [oscillate,norm_mul,RCLike.norm_conj,norm_pow,unit_norm h,one_pow,
    mul_one,sum_const,card_range,nsmul_eq_mul,le_refl]

theorem rectangle (h : Complex.normSq z = 1) (n : ℕ) :
    (Complex.normSq (sweep n z):ℂ) =
      2 * (∑ g : Gap n, oscillate z (lo g) (n-1-hi g)) + rim n z := by
  let F (i j : ℕ) := oscillate z i (n-1-j)
  have a (i j : ℕ) (p : j < n) : F i j = z^(i+j) * conj (z^(n-1)) := by
    calc
      _ = z^i * conj (z^(n-1-j)) * (z^j * conj (z^j)) := by
        rw [Complex.mul_conj,map_pow Complex.normSq,h,one_pow,Complex.ofReal_one,mul_one]; rfl
      _ = _ := by
        conv_rhs => rw [pow_add,show n-1=n-1-j+j from by omega,pow_add,map_mul]
        ring
  have g := square n F (fun i j p q => by rw [a i j q,a j i p,Nat.add_comm])
  have b : ∑ g : Gap n, oscillate z (lo g) (n-1-hi g) =
      ∑ j ∈ range n, ∑ i ∈ range j, F i j := by
    rw [Fintype.sum_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, F i j) n]
    exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun i => F i j.val) j.val
  rw [b,← Complex.mul_conj,sweep,map_sum,
    ← sum_range_reflect (fun i => conj (z^i)) n,mul_sum]
  simp only [sum_mul]
  exact g

theorem sweep_identity (h : Complex.normSq z = 1) (n : ℕ) :
    residual n z = ((Complex.normSq (sweep n z):ℂ)+2-rim n z) /
      (2*(Circle.multiplicity n:ℂ)) := by
  rw [rectangle h,residual]
  ring

end ClockNetwork.Hands
