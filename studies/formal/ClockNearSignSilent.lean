import Formal.ClockNearSignEcho

/-!
Real return amplitudes through a window make the two lists identical up to a common change of frame, even when every pair has a nonzero overlap.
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

theorem real_match (u : Orbit f) (e : Mirror f g)
    (s : ∀ l < m, conj (SignWindow.lag f l) = SignWindow.lag f l) :
    Initial m f g (fun _ => 1) := by
  have q (i j : ℕ) (h : i+j < m) : Agrees f g (fun _ => 1) i (i+j) := by
    rw [Agrees,e i (i+j),stationary u,s _ (by omega),map_one,one_mul,one_mul]
  refine ⟨by simp,?_⟩
  intro i r j t
  rcases le_total i j with p|p
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
    exact q i k t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  exact other (q j k r)

theorem overlaps (h : a^2+b^2=1) (p : 0 < a) (s : i < n+2) (t : j < n+2) :
    dot (orbit n a b i) (orbit n a b j) ≠ 0 := by
  have o (i j : ℕ) (r : i+j < n+2) :
      dot (orbit n a b i) (orbit n a b (i+j)) ≠ 0 := by
    rw [stationary (source n h)]
    change echo n a b j ≠ 0
    rw [short _ _ (by omega)]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')
  rcases le_total i j with q|q
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
    exact o i k t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [← dual]
  exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (o j k s)

theorem silent (h : a^2+b^2=1) (e : m ≤ n+2) : ¬Direction (step n a b) (extra n) m := by
  have u := source n h
  have v := opposite (valid n h) (ready n)
  refine (phase_match u v).mpr ⟨_,real_match u (SignWindow.mirror (valid n h) (ready n)) ?_⟩
  intro l p
  change conj (echo n a b l) = echo n a b l
  rw [short _ _ (by omega),map_pow,Complex.conj_ofReal]

end ClockNetwork.NearSign
