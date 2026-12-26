import Formal.ClockStoragePhysical
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
Work in the ring of integers of a finite Galois extension. A single
automorphism reduces to the p-th power on all the roots at once.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Finset

open scoped NumberField
open NumberField
def Frobenius (S : Type) [CommRing S] (p : ℕ) :=
  ∃ (Q : Ideal S) (σ : S →+* S), Q.IsPrime ∧ CharP (S ⧸ Q) p ∧
  ∀ x, Ideal.Quotient.mk Q (σ x) = (Ideal.Quotient.mk Q x)^p

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
theorem exists_frobenius (p : ℕ) (h : Nat.Prime p) : Frobenius (𝓞 K) p := by
  letI : NeZero p := ⟨h.ne_zero⟩
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have a : (p:ℤ) ≠ 0 := by exact_mod_cast h.ne_zero
  haveI : P.IsPrime := (Ideal.span_singleton_prime a).mpr (Nat.prime_iff_prime_int.mp h)
  obtain ⟨Q,hQ,l⟩ := Ideal.nonempty_primesOver (S:=𝓞 K) P
  letI : Q.IsPrime := hQ
  letI : Q.LiesOver P := l
  have q0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (show P ≠ ⊥ by unfold P;rw [Ne,Ideal.span_singleton_eq_bot];exact a) Q
  haveI : Finite (𝓞 K ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot _ q0
  haveI : CharP (𝓞 K ⧸ Q) p := by
    rw [CharP.charP_iff_prime_eq_zero h]
    have n := (Ideal.mem_of_liesOver Q P (p:ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr n)
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  obtain ⟨σ,m⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) Q
  let f := MulSemiringAction.toAlgHom ℤ (𝓞 K) σ
  refine ⟨Q,f.toRingHom,hQ,inferInstance,?_⟩
  have z : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← Ideal.over_def Q P,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
      Nat.card_eq_fintype_card,ZMod.card]
  intro x
  rw [← z]
  exact AlgHom.IsArithFrobAt.mk_apply m x

end ClockNetwork.Arithmetic
