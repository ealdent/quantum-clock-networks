import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NoncommRing

/-! # Jets of matrix fields with the order of all products retained -/
noncomputable section
namespace ADM.AffineJet
open Polynomial Finset
set_option maxHeartbeats 800000

variable {R : Type*} [Ring R] {n k : ℕ} {A B U V : R[X]}

def Same (k : ℕ) (A B : R[X]) : Prop := ∀ i ≤ k, A.coeff i = B.coeff i

theorem Same.refl (k : ℕ) (A : R[X]) : Same k A A := fun _ _ => rfl

theorem Same.symm (h : Same k A B) : Same k B A := fun i hi => (h i hi).symm

theorem Same.trans (h : Same k A B) (e : Same k B U) : Same k A U :=
  fun i hi => (h i hi).trans (e i hi)

theorem Same.mul (h : Same k A B) (e : Same k U V) : Same k (A*U) (B*V) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have t := Finset.mem_antidiagonal.mp hx
  rw [h _ (by omega : x.1 ≤ k),e _ (by omega : x.2 ≤ k)]

def cut (k : ℕ) (A : R[X]) := ∑ i ∈ Finset.range (k+1), monomial i (A.coeff i)

theorem coeff_cut (k : ℕ) (A : R[X]) (n : ℕ) :
    (cut k A).coeff n = if n ≤ k then A.coeff n else 0 := by
  simp [cut,finset_sum_coeff,coeff_monomial,Nat.lt_succ_iff]

theorem cut_same (k : ℕ) (A : R[X]) : Same k (cut k A) A :=
  fun i hi => by rw [coeff_cut,if_pos hi]

theorem Same.cut_eq (h : Same k A B) : cut k A = cut k B := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem Same.inverse (h : Same k (U*A) 1) (e : Same k (A*V) 1) : Same k U V := by
  have a := (Same.refl k U).mul e
  have b := h.mul (Same.refl k V)
  rw [mul_one,← mul_assoc] at a
  rw [one_mul] at b
  exact a.symm.trans b

structure Inverts (k : ℕ) (A U : R[X]) : Prop where
  left : Same k (U*A) 1
  right : Same k (A*U) 1

theorem Inverts.unique (h : Inverts k A U) (e : Inverts k A V) :
    cut k U = cut k V := (h.left.inverse e.right).cut_eq

theorem power_zero (h : A.coeff 0 = 0) (m n : ℕ) (hm : m < n) :
    (A^n).coeff m = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ,coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have t := Finset.mem_antidiagonal.mp hx
    by_cases he : x.2 = 0
    · rw [he,h,mul_zero]
    · rw [ih x.1 (by omega),zero_mul]

def partialInverse (k : ℕ) (Z : R[X]) := ∑ i ∈ Finset.range (k+1), (1-Z)^i

theorem partial_left (k : ℕ) (Z : R[X]) (h : Z.coeff 0 = 1) :
    Same k (partialInverse k Z * Z) 1 := by
  have e : partialInverse k Z * Z = 1 - (1-Z)^(k+1) := by
    induction k with
    | zero => simp [partialInverse]
    | succ k ih =>
      have b : partialInverse (k+1) Z = partialInverse k Z + (1-Z)^(k+1) :=
        Finset.sum_range_succ _ _
      rw [b,add_mul,ih,pow_succ _ (k+1),mul_sub,mul_one]
      abel
  intro j hj
  rw [e,coeff_sub,power_zero (by simp [h]) j _ (by omega),sub_zero]

theorem partial_right (k : ℕ) (Z : R[X]) (h : Z.coeff 0 = 1) :
    Same k (Z * partialInverse k Z) 1 := by
  have e : Z * partialInverse k Z = partialInverse k Z * Z := by
    rw [partialInverse,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((Commute.one_right Z).sub_right (Commute.refl _)).pow_right i |>.eq
  rw [e]
  exact partial_left k Z h

def inverse (k : ℕ) (A : R[X]) (u : Rˣ) :=
  partialInverse k (C (↑u⁻¹ : R) * A) * C (↑u⁻¹ : R)

theorem inverts_inverse (k : ℕ) (A : R[X]) (u : Rˣ) (h : A.coeff 0 = ↑u) :
    Inverts k A (inverse k A u) := by
  let v := C (↑u⁻¹ : R)
  have hl : Same k (inverse k A u * A) 1 := by
    rw [inverse,mul_assoc]
    exact partial_left k _ (by simp [h])
  have hr : Same k (A * (v * partialInverse k (A*v))) 1 := by
    rw [← mul_assoc]
    exact partial_right k _ (by simp [v,h])
  exact ⟨hl,((Same.refl k A).mul (hl.inverse hr)).trans hr⟩

theorem Inverts.product (a : Inverts k A U) (b : Inverts k B V) :
    Inverts k (B*A) (U*V) := by
  constructor
  · have h := ((Same.refl k U).mul b.left).mul (Same.refl k A)
    rw [← mul_assoc,mul_one,mul_assoc (U*V)] at h
    exact h.trans a.left
  · have h := ((Same.refl k B).mul a.right).mul (Same.refl k V)
    rw [← mul_assoc,mul_one,mul_assoc (B*A)] at h
    exact h.trans b.right

#print axioms Same.mul
#print axioms Same.cut_eq
#print axioms Same.inverse
#print axioms power_zero
#print axioms inverts_inverse
#print axioms Inverts.product
end ADM.AffineJet
