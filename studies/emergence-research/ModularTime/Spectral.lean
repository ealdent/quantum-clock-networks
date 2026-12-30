import ModularTime.Strip

/-! Coordinate form of the energy prediction problem. The marks U are
given in an eigenbasis of their average B. V changes coordinates to an
eigenbasis of the predictor. No simultaneous diagonalization is used. -/
namespace ModularTime.Mixed
open Real Finset
open scoped ComplexConjugate
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def row (v u : J → ℂ) := ∑ j, v j * u j
def size (u : J → ℂ) := ∑ j, ‖u j‖^2
def entropy (p : I → ℝ) := -∑ i, p i * log (p i)

theorem cnorm (z : ℂ) : conj z * z = (↑(‖z‖^2) : ℂ) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem rowsum (u : J → ℂ) : ∑ j, conj (u j) * u j = (↑(size u) : ℂ) := by
  simp only [cnorm,size,Complex.ofReal_sum]

theorem cauchy (u v : J → ℂ) :
    ‖∑ i, u i * v i‖^2 ≤ size u * size v := by
  have a := norm_sum_le univ (fun i => u i*v i)
  simp only [norm_mul] at a
  have b := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have c := pow_le_pow_left₀ (norm_nonneg _) (a.trans b) 2
  rw [mul_pow, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at c
  exact c

structure Experiment (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] where
  p : I → ℝ
  s : J → ℝ
  u : I → J → ℂ
  v : K → J → ℂ
  positive : ∀ i, 0 < p i
  faithful : ∀ j, 0 < s j
  weight : ∑ i, p i = 1
  unit : ∀ i, size (u i) = 1
  diagonal : ∀ j, ∑ i, p i * ‖u i j‖^2 = s j
  change : ∀ a b : J → ℂ, ∑ k, conj (row (v k) a) * row (v k) b = ∑ j, conj (a j)*b j

namespace Experiment
variable (A : Experiment I J K)

def w (i : I) (k : K) := row (A.v k) (A.u i)

theorem norm_iso (a : J → ℂ) : size (fun k => row (A.v k) a) = size a := by
  have h := A.change a a
  rw [rowsum (fun k => row (A.v k) a),rowsum] at h
  exact Complex.ofReal_injective h

theorem norm_w (i : I) : size (A.w i) = 1 :=
  (A.norm_iso (A.u i)).trans (A.unit i)

theorem col (j : J) : ∑ k, ‖A.v k j‖^2 = 1 := by
  classical
  let e (l : J) : ℂ := if j = l then 1 else 0
  have h (k) : row (A.v k) e = A.v k j := by simp [row,e]
  have n := A.norm_iso e
  simp only [size,h] at n
  rw [n,sum_eq_single j]
  · simp [e]
  · intro k _ ne
    simp [e,ne.symm]
  · simp

theorem trace : ∑ j, A.s j = 1 := by
  simp_rw [← A.diagonal]
  rw [sum_comm]
  simp_rw [← mul_sum, show ∀ i, ∑ j, ‖A.u i j‖^2 = 1 from A.unit,mul_one,A.weight]

def cost (d : I → K → ℝ) := ∑ i, A.p i * ∑ k, ‖A.w i k‖^2 * d i k

/-- This is the weighted Gaussian estimate when d is squared energy
error times the inverse temperature. -/
def Estimate (d : I → K → ℝ) (Z : ℝ) :=
  ∀ (k : K) (b : J → ℂ), ∑ i, exp (-d i k) * ‖row b (A.u i)‖^2 ≤ Z * size b

def coeff (q : I × K × J) : ℂ :=
  A.p q.1 * (conj (A.w q.1 q.2.1) * (A.v q.2.1 q.2.2 * A.u q.1 q.2.2))

def rate (d : I → K → ℝ) (q : I × K × J) : ℝ :=
  -log (A.p q.1)/2 + -d q.1 q.2.1/2 + log (A.s q.2.2)/2

theorem total : ∑ q, A.coeff q = 1 := by
  simp only [Fintype.sum_prod_type,coeff,← mul_sum]
  convert (show (↑(∑ i, A.p i):ℂ) = 1 by rw [A.weight,Complex.ofReal_one]) using 1
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change A.p i * (∑ k, conj (A.w i k) * A.w i k) = _
  rw [rowsum,A.norm_w,Complex.ofReal_one,mul_one]

end Experiment
end
end ModularTime.Mixed
