import Formal.ClockSignWindowContinue

/-!
A window covers every relevant local test once it contains each active lag starting in every residue class modulo the pivot. The pivot itself needs only one occurrence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem silent (u : Orbit f) (v : Orbit g) (h : Initial n f g c) (k : l < n)
    (b : lag f l = 0) : lag g l = 0 := by
  have e := (lag_eq u v).mp (h.2 0 (by omega) (0+l) (by omega))
  have r (i : ℕ) : c i ≠ 0 := fun q => by simpa [q] using h.1 i
  have p : conj (c 0) ≠ 0 := by simpa using r 0
  rw [b] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero p (r _))

theorem pivot (u : Orbit f) (v : Orbit g) (w : ∀ i, Complex.normSq (r i) = 1)
    (q : ∀ i, r (i+t) = a*r i) (p : Agrees f g r 0 (0+t)) (i : ℕ) :
    Agrees f g r i (i+t) := by
  have e (j : ℕ) : conj (r j) * r (j+t) = a := by
    rw [q,mul_left_comm,← Complex.normSq_eq_conj_mul_self,w,Complex.ofReal_one,mul_one]
  rw [lag_eq u v,e]
  rwa [lag_eq u v,e] at p

theorem complete (u : Orbit f) (v : Orbit g) (h : Initial n f g c)
    (p : 0 < t) (k : t ≤ d) (b : d < n) (q : lag f t ≠ 0)
    (e : ∀ l ≤ d, l ≠ t → lag f l ≠ 0 → t+l ≤ n) :
    ∃ r, Strip d f g r := by
  obtain ⟨a,m,r⟩ := multiplier u v h q (by omega)
  let z := repeatPhase t a c
  have w : ∀ i, Complex.normSq (z i) = 1 := unit_repeat m h.1
  have l : ∀ i, z (i+t) = a*z i := repeats p
  have a0 (i j : ℕ) (a1 : i < n) (y : j < n) : Agrees f g z i j := by
    unfold Agrees
    rw [show z i = c i from on_prefix p r i a1,show z j = c j from on_prefix p r j y]
    exact h.2 i a1 j y
  refine ⟨z,w,?_⟩
  intro i j x y
  obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le x
  by_cases same : l' = t
  · subst l'
    exact pivot u v w l (a0 _ _ (by omega) (by omega)) _
  rw [lag_eq u v]
  by_cases nz : lag f l' = 0
  · rw [silent u v h (by omega) nz,nz,mul_zero]
  have box := e l' (by omega) same nz
  have b0 := Nat.mod_lt i p
  change lag f l' = Ratios z i l' * lag g l'
  rw [reduce p l m]
  exact (lag_eq u v).mp (a0 _ _ (by omega) (by omega))

end ClockNetwork.SignWindow
