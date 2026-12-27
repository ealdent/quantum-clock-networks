import Formal.ClockQuantum

/-!
The graph Laplacian plus a diagonal potential. These results apply to
the actual complex operator and its expectation. Vanishing energy
forces each local squared difference and each nonzero penalty to vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

namespace Laplacian

variable (L : X → X → Prop) (b : X → ℝ)

def H (ψ : X → ℂ) (x : X) : ℂ :=
  b x * ψ x + ∑ y, if L x y then ψ x - ψ y else 0

def edge (ψ : X → ℂ) (x y : X) :=
  if L x y then Complex.normSq (ψ x - ψ y) else 0

def energy (ψ : X → ℂ) : ℝ :=
  (∑ x, b x * Complex.normSq (ψ x)) + (∑ x, ∑ y, edge L ψ x y) / 2

theorem identity (sym : ∀ x y, L x y → L y x) (u v : X → ℂ) :
    (∑ x, conj (u x) * H L b v x) =
      (∑ x, (b x : ℂ) * conj (u x) * v x) +
        (∑ x, ∑ y, if L x y then conj (u x - u y) * (v x - v y) else 0) / 2 := by
  let k (x y : X) := conj (u x) * (if L x y then v x - v y else 0)
  have ap : (∑ x, conj (u x) * H L b v x) =
      (∑ x, (b x : ℂ) * conj (u x) * v x) + ∑ x, ∑ y, k x y := by
    simp only [H,k,mul_add,mul_sum,sum_add_distrib]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  rw [ap]; congr 1
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : L i j
  · simp [k,h,sym i j h]; ring
  simp [k,h,mt (sym j i) h]

theorem expectation (sym : ∀ x y, L x y → L y x) (ψ : X → ℂ) :
    (∑ x, conj (ψ x) * H L b ψ x).re = energy L b ψ := by
  rw [identity L b sym,energy]
  simp only [Complex.add_re,Complex.re_sum,Complex.div_ofNat_re]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : L i j
  · simp [edge,h,Complex.normSq_apply]; ring
  simp [edge,h]

theorem hermitian (sym : ∀ x y, L x y → L y x) (u v : X → ℂ) :
    (∑ x, conj (u x) * H L b v x) = ∑ x, conj (H L b u x) * v x := by
  have a := congrArg (fun z => conj z) (identity L b sym v u)
  simp only [map_sum,map_mul,map_add,map_div₀,map_ofNat,Complex.conj_ofReal,
    starRingEnd_self_apply] at a
  rw [identity L b sym]
  conv_rhs => arg 2; ext x; rw [mul_comm]
  rw [a]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> simp only [map_mul,starRingEnd_self_apply,map_zero]
  ring

omit [Fintype X] in
theorem edge_nn (ψ : X → ℂ) (x y : X) : 0 ≤ edge L ψ x y := by
  unfold edge; split
  · exact Complex.normSq_nonneg _
  exact le_rfl

theorem nonneg (hb : ∀ x, 0 ≤ b x) (ψ : X → ℂ) : 0 ≤ energy L b ψ :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (hb i) (Complex.normSq_nonneg _))
    (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => edge_nn L ψ i j) (by norm_num))

theorem zero (hb : ∀ x, 0 ≤ b x) (ψ : X → ℂ) :
    energy L b ψ = 0 ↔
      (∀ x, b x ≠ 0 → ψ x = 0) ∧ (∀ x y, L x y → ψ x = ψ y) := by
  let p (x : X) := b x * Complex.normSq (ψ x)
  let q (x : X) := ∑ y, edge L ψ x y
  have pn (x : X) (_ : x ∈ univ) : 0 ≤ p x := mul_nonneg (hb _) (Complex.normSq_nonneg _)
  have qn (x : X) (_ : x ∈ univ) : 0 ≤ q x := sum_nonneg fun _ _ => edge_nn L ψ _ _
  constructor
  · intro e
    change (∑ x, p x) + (∑ x, q x) / 2 = 0 at e
    have a := sum_nonneg pn
    have c := sum_nonneg qn
    constructor
    · intro x n
      have z := (sum_eq_zero_iff_of_nonneg pn).mp (by linarith) x (mem_univ _)
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp z).resolve_left n)
    intro x y h
    have z := (sum_eq_zero_iff_of_nonneg qn).mp (by linarith) x (mem_univ _)
    have r := (sum_eq_zero_iff_of_nonneg
      (s := univ) (f := edge L ψ x) (fun j _ => edge_nn L ψ x j)).mp z y (mem_univ _)
    rw [edge,if_pos h] at r
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp r)
  · rintro ⟨h,k⟩
    have pz (x : X) : b x * Complex.normSq (ψ x) = 0 := by
      by_cases a : b x = 0
      · rw [a,zero_mul]
      simp [h x a]
    have qz (x y : X) : edge L ψ x y = 0 := by
      by_cases a : L x y
      · simp [edge,a,k x y a]
      simp [edge,a]
    simp [energy,pz,qz]

theorem stationary (hb : ∀ x, 0 ≤ b x) {ψ : X → ℂ} (e : energy L b ψ = 0) :
    H L b ψ = 0 := by
  obtain ⟨p,q⟩ := (zero L b hb ψ).mp e
  funext x
  have z : (b x : ℂ) * ψ x = 0 := by
    by_cases h : b x = 0
    · simp [h]
    rw [p x h,mul_zero]
  rw [H,z,zero_add]
  exact sum_eq_zero fun y _ => by split <;> [exact sub_eq_zero.mpr (q x y (by assumption)); rfl]

end Laplacian

end ClockNetwork
