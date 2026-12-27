import Formal.ClockArithmeticPower

/-!
Use an orbit calculation over any residue field to force one
coefficient block to vanish while later blocks stay fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {S : Type} [CommRing S] {n : ℕ} {i : Fin 6}
structure Family (S : Type) [CommRing S] (i : Fin 6) (n : ℕ) where
  y : Fin n → S
  inj : Function.Injective y
  root : ∀ j, poly (y j) i = 0

def Fixes (σ : S →+* S) (later : List (Fin 6)) :=
  ∀ i ∈ later, ∀ x, poly x i = 0 → σ x = x

theorem Fixes.blends {σ : S →+* S} {later : List (Fin 6)}
    (s : Fixes σ later) (b : Family S i n) (h : i ∈ later) (z : Fin n → ℤ) :
    σ (blend b.y z) = blend b.y z := blend_same σ z fun j => s i h _ (b.root j)

structure Test (i : Fin 6) (n p k : ℕ) (later : List (Fin 6)) : Prop where
  good : Good p
  rank : ∀ (R : Type) [CommRing R] [CharP R p],
    ∃ W : Matrix (Fin n) (Fin n) R, ∀ x : R, poly x i = 0 →
    ∀ a : Fin n, ∑ b, W a b * rowAt p k b.val x = x ^ a.val
  rest : ∀ (R : Type) [CommRing R] [CharP R p],
    ∀ j ∈ later, ∀ x : R, poly x j = 0 → x^(p^k) = x

variable {p k : ℕ} {later : List (Fin 6)} [IsDomain S] [CharZero S]
theorem Test.isolate (t : Test i n p k later) (l : Frobenius S p)
    (b : Family S i n) (c : Fin n → ℤ) (z : ∑ j, c j = 0)
    (e : ∀ σ : S →+* S, Fixes σ later → σ (blend b.y c) = blend b.y c) :
    ∀ j, c j = 0 := by
  obtain ⟨Q,σ,hQ,cp,h⟩ := l
  letI : Q.IsPrime := hQ
  letI : CharP (S ⧸ Q) p := cp
  let f := Ideal.Quotient.mk Q
  obtain ⟨W,u⟩ := t.rank (S ⧸ Q)
  have a := injective t.good f b.inj b.root
  apply unique σ f h b.y a W (k:=k) _ c z
  · exact e _ fun j hj x r => stationary t.good f σ h r k (t.rest _ j hj)
  intro i j
  exact u _ (by rw [← natural,b.root,map_zero]) i

end ClockNetwork.Arithmetic
