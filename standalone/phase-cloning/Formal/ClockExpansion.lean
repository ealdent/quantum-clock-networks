import Formal.ClockCopies

/-!
Finite orthonormal families in the physical Hilbert space.
The waves need not span it. We retain the orthogonal complement
in all measurements.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable {K : Type} [Fintype K] [DecidableEq K]

def expand (v : K → X → ℂ) (c : K → ℂ) : X → ℂ := fun x => ∑ i, c i * v i x

variable (v : K → X → ℂ) (c a : K → ℂ)
omit [Fintype X] [DecidableEq K] in
theorem expand_eq : expand v c = ∑ i, c i • v i := by
  funext x; simp only [expand,sum_apply,Pi.smul_apply,smul_eq_mul]

omit [DecidableEq K] in
theorem right_sum (u : X → ℂ) : dot u (expand v c) = ∑ i, c i * dot u (v i) := by
  simp only [dot,expand,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

omit [DecidableEq K] in
theorem left_sum (u : X → ℂ) : dot (expand v c) u = ∑ i, conj (c i) * dot (v i) u := by
  rw [← dual,right_sum,map_sum]
  simp only [map_mul,dual]

omit [Fintype X] [DecidableEq K] in
theorem apply_expansion (G : Operator X) (r : K → ℝ) (h : ∀ i, Eigen G (r i) (v i)) :
    G (expand v c) = expand v (fun i => c i * r i) := by
  rw [expand_eq,expand_eq,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,show G (v i) = _ from h i,mul_smul]

structure Family (K X : Type) [DecidableEq K] [Fintype X] where
  vec : K → X → ℂ
  orth : ∀ i j, dot (vec i) (vec j) = if i = j then 1 else 0

namespace Family
variable (B : Family K X) (i : K)

theorem component : dot (B.vec i) (expand B.vec c) = c i := by
  rw [right_sum]
  simp [B.orth]

theorem coordinates :
    dot (expand B.vec a) (expand B.vec c) = dot a c := by
  rw [left_sum]; simp only [B.component]; rfl

def coefficients (u : X → ℂ) (k : K) := dot (B.vec k) u
def restPart (u : X → ℂ) := fun x => u x - expand B.vec (B.coefficients u) x

variable (u w : X → ℂ)

theorem diagonal : dot (expand B.vec (B.coefficients u)) w =
    dot (B.coefficients u) (B.coefficients w) := by
  rw [left_sum]; rfl

theorem second : dot u (expand B.vec (B.coefficients w)) =
    dot (B.coefficients u) (B.coefficients w) := by
  rw [← dual,diagonal,dual]

theorem split :
    dot (B.restPart u) (B.restPart w) =
    dot u w - dot (B.coefficients u) (B.coefficients w) := by
  have d (p q r : X → ℂ) : dot p (fun x => q x-r x) = dot p q-dot p r := by
    simp only [dot,mul_sub,sum_sub_distrib]
  have e (p q r : X → ℂ) : dot (fun x => q x-r x) p = dot q p-dot r p := by
    rw [← dual,d,map_sub,dual,dual]
  unfold restPart
  rw [d,e,e,diagonal,second,coordinates]
  ring

theorem bessel : weight (B.coefficients u) ≤ weight u := by
  have a := B.split u u
  rw [dot_self,dot_self,dot_self,← Complex.ofReal_sub,Complex.ofReal_inj] at a
  linarith [weight_nn (B.restPart u)]

end Family

end ClockNetwork.Register
