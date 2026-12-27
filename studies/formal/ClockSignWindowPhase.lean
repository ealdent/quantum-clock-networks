import Formal.ClockSignWindowForever

/-!
Failure to discriminate a finite prefix fixes relative phases on every overlap edge. A single nonzero lag enforces one common phase multiplier throughout that prefix.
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

def Initial (n : ℕ) (f g : ℕ → X → ℂ) (c : ℕ → ℂ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧ ∀ i < n, ∀ j < n, Agrees f g c i j

theorem phase_match (u : Orbit f) (v : Orbit g) :
    ¬Window f g n ↔ ∃ c, Initial n f g c := by
  rw [Window,criterion (cut u n) (cut v n),not_not,equality (cut u n) (cut v n)]
  constructor
  · rintro ⟨k,w,r⟩
    let c (i : ℕ) := if p : i < n then k ⟨i,p⟩ else 1
    refine ⟨c,?_,?_⟩
    · intro i
      by_cases a : i < n <;> simp [c,a,w]
    intro i a j b
    simpa only [Agrees,c,dif_pos a,dif_pos b,sectionOf] using r ⟨i,a⟩ ⟨j,b⟩
  rintro ⟨c,w,h⟩
  exact ⟨fun i => c i.val,fun i => w i.val,fun i j => h _ i.isLt _ j.isLt⟩

theorem lag_eq (u : Orbit f) (v : Orbit g) :
    Agrees f g c i (i+t) ↔ lag f t = conj (c i) * c (i+t) * lag g t := by
  rw [Agrees,stationary u,stationary v]

theorem multiplier (u : Orbit f) (v : Orbit g) (h : Initial n f g c)
    (r : lag f t ≠ 0) (k : t < n) :
    ∃ a : ℂ, Complex.normSq a = 1 ∧ ∀ i, i+t < n → c (i+t) = a*c i := by
  have e (i : ℕ) (l : i+t < n) := (lag_eq u v).mp (h.2 i (by omega) _ l)
  have z : lag f t = conj (c 0) * c t * lag g t := by
    simpa only [zero_add] using e 0 (by omega)
  have y : lag g t ≠ 0 := by
    intro a
    exact r (by rw [z,a,mul_zero])
  refine ⟨conj (c 0) * c t,?_,?_⟩
  · rw [Complex.normSq_mul,Complex.normSq_conj,h.1,h.1,mul_one]
  intro i l
  have a := mul_right_cancel₀ y ((e i l).symm.trans z)
  rw [← a,mul_right_comm,← Complex.normSq_eq_conj_mul_self,h.1,Complex.ofReal_one,one_mul]

end ClockNetwork.SignWindow
