import Formal.ClockNearSignResult

/-!
For nonorthogonal neighbors a single phase increment controls the whole list. This reduces matching to one scalar identity per lag.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.NearSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open LateSign (Space head start extra ket gate cycle mode triangle sample)

theorem build (u : Orbit f) (v : Orbit g) (k : Complex.normSq z = 1)
    (e : ∀ l < m, SignWindow.lag f l = z^l * SignWindow.lag g l) :
    Initial m f g (fun i => z^i) := by
  have r (i : ℕ) : Complex.normSq (z^i) = 1 := by rw [map_pow,k,one_pow]
  have p (i j : ℕ) (s : i+j < m) : Agrees f g (fun i => z^i) i (i+j) := by
    rw [lag_eq u v,pow_add,← mul_assoc,← Complex.normSq_eq_conj_mul_self,r,
      Complex.ofReal_one,one_mul,e _ (by omega)]
  refine ⟨r,?_⟩
  intro i a j b
  rcases le_total i j with q|q
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
    exact p i k b
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
  exact other (p j k a)

theorem forced (u : Orbit f) (v : Orbit g) (k : Initial m f g c)
    (w : SignWindow.lag g 1 ≠ 0) (e : SignWindow.lag f 1 = z * SignWindow.lag g 1) :
    ∀ i < m, c i = z^i * c 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro p
    have b := (lag_eq u v).mp (k.2 i (by omega) (i+1) p)
    rw [e] at b
    have r := mul_right_cancel₀ w b
    rw [pow_succ',mul_assoc,← ih (by omega),r,mul_right_comm,
      ← Complex.normSq_eq_conj_mul_self,k.1,Complex.ofReal_one,one_mul]

theorem linear (u : Orbit f) (v : Orbit g) (k : Complex.normSq z = 1)
    (w : SignWindow.lag g 1 ≠ 0) (e : SignWindow.lag f 1 = z * SignWindow.lag g 1) :
    ¬ Window f g m ↔ ∀ i < m, SignWindow.lag f i = z^i * SignWindow.lag g i := by
  rw [phase_match u v]
  refine ⟨?_,fun h => ⟨_,build u v k h⟩⟩
  rintro ⟨c,h⟩ i l
  have b := (lag_eq u v).mp (h.2 0 (by omega) (0+i) (by omega))
  rw [zero_add,forced u v h w e _ l,mul_left_comm,← Complex.normSq_eq_conj_mul_self,h.1,
    Complex.ofReal_one,mul_one] at b
  exact b

end ClockNetwork.NearSign
