import Formal.ClockExchange

/-!
The independent fields with unit-strength projectors have a Poincaré
constant of one. We prove the bound by applying the two-copy exchange
inequality to a product of the reference and tested amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V : Type} [DecidableEq V] [Fintype V] (h : Field V) (u : (V → Bool) → ℂ)

open scoped ComplexConjugate
open Readout

def oneSite (i : V) (p : V → Bool) (b : Bool) :=
  h.amp i b * u p - h.amp i (p i) * u (Function.update p i b)

def field (u : (V → Bool) → ℂ) :=
  (∑ i, ∑ p, ∑ b, Complex.normSq (oneSite h u i p b)) / 2

def pairWave (x : Pair V) := init h x.1 * u x.2

def rest (i : V) (p : V → Bool) := ∏ j ∈ univ.erase i, h.amp j (p j)

theorem rest_sum (i : V) (w : Bool → ℝ) :
    (∑ q, Complex.normSq (rest h i q) * w (q i)) = ∑ b, w b := by
  let r (j : V) (b : Bool) := if j = i then w b else Complex.normSq (h.amp j b)
  have row (q : V → Bool) : Complex.normSq (rest h i q) * w (q i) = ∏ j, r j (q j) := by
    rw [← prod_erase_mul univ _ (mem_univ i),rest,map_prod]
    have a : r i (q i) = w (q i) := if_pos rfl
    rw [a]
    congr 1
    exact prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm
  simp only [row]
  rw [← Fintype.prod_sum r,Fintype.prod_eq_single i]
  · simp [r]
  intro j e; simpa [r,e] using h.unit j

theorem single_cost (i : V) : change (pairWave h u) {i} =
    ∑ p, ∑ b, Complex.normSq (oneSite h u i p b) := by
  rw [change,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← rest_sum h i (fun b => Complex.normSq (oneSite h u i p b))]
  refine sum_congr rfl fun q _ => ?_
  have a : init h q = rest h i q * h.amp i (q i) :=
    (prod_erase_mul univ _ (mem_univ i)).symm
  have b : init h (Function.update q i (p i)) = rest h i q * h.amp i (p i) := by
    rw [init,← prod_erase_mul univ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [distance,single,← Complex.normSq_mul]
  simp only [pairWave,oneSite,a,b]
  congr 1; ring

theorem full_cost : change (pairWave h u) univ =
    2 * (weight u - Complex.normSq (dot (init h) u)) := by
  have term (p q : V → Bool) : distance (pairWave h u) univ (p,q) =
      Complex.normSq (init h p) * Complex.normSq (u q) +
      Complex.normSq (u p) * Complex.normSq (init h q) -
      2 * ((conj (init h q) * u q) * conj (conj (init h p) * u p)).re := by
    simp only [distance,pairWave,exchange,mem_univ,if_true,Complex.normSq_sub,
      map_mul,starRingEnd_self_apply]
    rw [mul_comm (Complex.normSq (u p))]
    congr 3
    ring
  rw [change,Fintype.sum_prod_type]
  simp only [term,sum_sub_distrib,sum_add_distrib,← Complex.re_sum,← mul_sum,← sum_mul,
    ← map_sum]
  change weight (init h) * weight u + weight u * weight (init h) -
    2 * (dot (init h) u * conj (dot (init h) u)).re = _
  rw [init_unit,Complex.mul_conj,Complex.ofReal_re]
  ring

theorem product_gap :
    weight u - Complex.normSq (dot (init h) u) ≤ field h u := by
  have a := many (pairWave h u) univ
  rw [full_cost] at a
  simp only [single_cost] at a
  unfold field; linarith

theorem projected_cost (c : ℂ) :
    weight (fun p => u p - c * init h p) ≤
      field h u + Complex.normSq (dot (init h) u - c) := by
  rw [difference,init_unit,Complex.normSq_sub,mul_comm (conj c)]
  linarith [product_gap h u]

end ClockNetwork.Program
