import Formal.ClockAlternatingSumDet

/-!
Two different unordered sets would give two independent alternating coordinates on a full row restriction. The factorization allows at most one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.AlternatingSum
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can Alphabet word)
open GridRadius (Hidden Feasible Best Fits)
attribute [-instance] Fintype.decidablePiFintype
variable {v : Fin d → ℤ} {R D : ℕ} {u : Fin d → Z}
variable {S : Finset (I → Z)} {X Y : I → Z}
variable {P Q : Finset (Fin d)} {U : Matrix Z I ℂ} {V : Matrix I Z ℂ}


def Closed (S : Finset (I → Z)) (X : I → Z) :=
  ∀ σ : Equiv.Perm I, X ∘ σ ∈ S

theorem interpolation (p : Covers (plain ρ I) S) (b : Closed S X)
    (a : Function.Injective X) :
    ∃ w, alt X (op (plain ρ I) w) = 1 ∧
      ∀ Y, Closed S Y → Set.range X ≠ Set.range Y → alt Y (op (plain ρ I) w) = 0 := by
  obtain ⟨w,q⟩ := p (fun x => if x = X then 1 else 0)
  refine ⟨w,?_,fun Y e d => ?_⟩
  · rw [alt,sum_eq_single_of_mem (Equiv.refl I) (mem_univ _)]
    · rw [q _ (b _)]
      simp
    intro σ _ h
    have n : X ∘ σ ≠ X := fun g => h (Equiv.ext fun k => a (congrFun g k))
    simp only [q _ (b _),if_neg n,mul_zero]
  apply sum_eq_zero
  intro σ _
  have t : Y ∘ σ ≠ X := by
    rintro rfl
    apply d
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨σ j,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨σ.symm j,by simp⟩
  simp only [q _ (e _),if_neg t,mul_zero]

theorem only_one (p : Covers (plain (U*V) I) S)
    (b : Closed S X) (c : Closed S Y) (a : Function.Injective X)
    (h : Function.Injective Y) : Set.range X = Set.range Y := by
  by_contra t
  obtain ⟨w,g,q⟩ := interpolation p b a
  obtain ⟨v,e,_⟩ := interpolation p c h
  have m := q Y c t
  rw [factor] at g e m
  exact (mul_ne_zero (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one g)) m

end ClockNetwork.AlternatingSum
