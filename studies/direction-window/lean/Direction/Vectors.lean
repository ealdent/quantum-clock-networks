import Direction.Imports

-- ClockQuantum.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

def weight (ψ : X → ℂ) := ∑ x, Complex.normSq (ψ x)

theorem weight_scale (ψ : X → ℂ) (a : ℂ) :
    weight (fun x => a * ψ x) = Complex.normSq a * weight ψ := by
  simp [weight,Complex.normSq_mul,mul_sum]

end ClockNetwork
end

-- ClockFidelity.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

namespace Readout
open scoped ComplexConjugate

def dot (g u : X → ℂ) := ∑ x, conj (g x) * u x

theorem dot_self (g : X → ℂ) : dot g g = (weight g:ℂ) := by
  simp only [dot,weight,Complex.ofReal_sum,← Complex.mul_conj]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem difference (u g : X → ℂ) (a : ℂ) :
    weight (fun x => u x - a * g x) =
      weight u + Complex.normSq a * weight g - 2 * (conj a * dot g u).re := by
  have e (x : X) : u x * conj (a * g x) = conj a * (conj (g x) * u x) := by
    rw [map_mul]; ring
  simp only [weight,Complex.normSq_sub,Complex.normSq_mul,e,
    sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,dot]

theorem cauchy (g u : X → ℂ) : Complex.normSq (dot g u) ≤ weight g * weight u := by
  have nn (v : X → ℂ) : 0 ≤ weight v := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases (nn g).eq_or_lt with e|p
  · have z (x : X) : g x = 0 := Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp e.symm x (mem_univ x))
    simp [dot,z,← e]
  have h := nn (fun x => u x - (dot g u / (weight g:ℂ)) * g x)
  rw [difference,Complex.normSq_div,Complex.normSq_ofReal,map_div₀,Complex.conj_ofReal,
    div_mul_eq_mul_div (conj (dot g u)),mul_comm (conj (dot g u)),Complex.mul_conj,
    ← Complex.ofReal_div,Complex.ofReal_re] at h
  field_simp at h
  linarith

end Readout

end ClockNetwork
end

-- ClockTwinEvolution.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance

open scoped ComplexConjugate
open Complex (I)
def rotation (d τ : ℝ) := Complex.exp (↑(d*τ) * I)

theorem flip_time (d τ : ℝ) : conj (rotation d τ) = rotation (-d) τ := by
  rw [rotation,rotation,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    neg_mul,Complex.ofReal_neg,neg_mul,mul_neg]

end ClockNetwork.Resonance
end

-- ClockTwinProjection.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

theorem dual (g h : X → ℂ) : conj (dot g h) = dot h g := by
  rw [dot,dot,map_sum]
  simp only [map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem weight_nn (u : X → ℂ) : 0 ≤ weight u := sum_nonneg fun _ _ => Complex.normSq_nonneg _

end ClockNetwork.Resonance
end

-- ClockTwinWidth.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable (u v : X → ℂ)

theorem scaled_dot (c : ℂ) : dot u (fun x => c * v x) = c * dot u v := by
  simp only [dot,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end ClockNetwork.Resonance
end

-- ClockCopies.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

abbrev Operator (X : Type) := (X → ℂ) →ₗ[ℂ] (X → ℂ)
def SymmetricOp (G : Operator X) := ∀ u v, dot u (G v) = dot (G u) v
def Eigen (G : Operator X) (r : ℝ) (v : X → ℂ) := G v = (r:ℂ) • v

variable (G : Operator X)
variable {I : Type} [Fintype I] [DecidableEq I]

end ClockNetwork.Register
end

-- ClockExpansion.lean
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

variable (u w : X → ℂ)

end Family

end ClockNetwork.Register
end

-- ClockProducts.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]

def tensor (v : I → X → ℂ) (x : I → X) := ∏ i, v i (x i)

theorem tensor_dot (v w : I → X → ℂ) :
    dot (tensor v) (tensor w) = ∏ i, dot (v i) (w i) := by
  rw [show ∏ i, dot (v i) (w i) =
    ∑ x : I → X, ∏ i, conj (v i (x i))*w i (x i) from
    Fintype.prod_sum (fun i y => conj (v i y)*w i y)]
  simp only [dot,tensor,map_prod,prod_mul_distrib]

variable (G : Operator X)

end ClockNetwork.Register
end

-- ClockMeterTrace.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
namespace Meter

def ket (z x : X) : ℂ := if z = x then 1 else 0

end Meter

end ClockNetwork.Resonance
end

-- ClockSelectorAlgebra.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y]

open scoped ComplexConjugate
variable (u v w : Y → ℂ) (c : ℂ)

theorem dot_scale_r : dot u (c • v) = c * dot u v := scaled_dot u v c
theorem dot_scale_l : dot (c • u) v = conj c * dot u v := by
  rw [← dual,dot_scale_r,map_mul,dual]

theorem dot_add_r : dot u (v+w) = dot u v + dot u w := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem dot_sub_r : dot u (v-w) = dot u v - dot u w := by
  simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dot_sub_l : dot (v-w) u = dot v u - dot w u := by
  rw [← dual,dot_sub_r,map_sub,dual,dual]

theorem weight_zero : weight u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_,fun p => by simp [p,weight]⟩
  funext i
  exact Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h i (mem_univ i))

variable (C : Family Bool Y)

end ClockNetwork.Selection
end

-- ClockSelectorHamiltonian.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y)

variable (F : Operator Y) (s : SymmetricOp F)
    (e : ℝ) (p : ∀ b, Eigen F e (C.vec b))

omit s p

open scoped ComplexConjugate
theorem dot_sum_r {I : Type} [Fintype I] (u : Y → ℂ) (v : I → Y → ℂ) :
    dot u (∑ i, v i) = ∑ i, dot u (v i) := by
  simp only [dot,Finset.sum_apply,mul_sum]
  rw [sum_comm]

end ClockNetwork.Selection
end

-- ClockOffsetQuadratic.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open scoped ComplexConjugate
abbrev Map (D R : Type) := (D → ℂ) →ₗ[ℂ] (R → ℂ)
variable (T : Map D R)

def back : Map R D where
  toFun v x := dot (T (Meter.ket x)) v
  map_add' _ _ := funext fun _ => Selection.dot_add_r ..
  map_smul' _ _ := funext fun _ => Selection.dot_scale_r ..

omit [Fintype R] in
theorem sum_kets (u : D → ℂ) : expand Meter.ket u = u := by
  funext x
  simp [expand,Meter.ket]

theorem pairing (u : D → ℂ) (v : R → ℂ) :
    dot u (back T v) = dot (T u) v := by
  have h : T u = expand (fun i => T (Meter.ket i)) u := by
    conv_lhs => rw [← sum_kets u,expand_eq,map_sum]
    rw [expand_eq]
    exact sum_congr rfl fun i _ => map_smul ..
  rw [h,left_sum];rfl

end ClockNetwork.Offset
end
