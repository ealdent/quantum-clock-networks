import Formal.ClockNearSignLinear

/-!
The chain uses consecutive one-step overlaps and a closing chord. Its imaginary parts are a complete finite list of scalar tests when neighbors overlap.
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

def chain (f : ℕ → X → ℂ) (l : ℕ) :=
  SignWindow.lag f 1 ^ l * conj (SignWindow.lag f l)

theorem real_iff (z : ℂ) : z.im = 0 ↔ conj z = z := by
  simp [Complex.ext_iff,neg_eq_iff_add_eq_zero]

theorem chain_eq (p : SignWindow.lag f 1 ≠ 0) (l : ℕ) :
    (chain f l).im = 0 ↔ SignWindow.lag f l =
      (SignWindow.lag f 1 / conj (SignWindow.lag f 1))^l * conj (SignWindow.lag f l) := by
  have h : conj (SignWindow.lag f 1)^l ≠ 0 := pow_ne_zero _ (by simpa using p)
  rw [real_iff,chain,map_mul,map_pow,starRingEnd_self_apply,div_pow,div_mul_eq_mul_div,
    eq_div_iff h,mul_comm (SignWindow.lag f l)]

theorem check (u : Orbit f) (v : Orbit g) (e : Mirror f g) (p : SignWindow.lag f 1 ≠ 0) :
    Window f g m ↔ ∃ i < m, (chain f i).im ≠ 0 := by
  have a (i : ℕ) : SignWindow.lag g i = conj (SignWindow.lag f i) := e 0 i
  have q : SignWindow.lag g 1 ≠ 0 := by rw [a];simpa using p
  let z := SignWindow.lag f 1 / conj (SignWindow.lag f 1)
  have k : Complex.normSq z = 1 := by
    unfold z
    rw [Complex.normSq_div,Complex.normSq_conj,
      div_self (Complex.normSq_pos.mpr p).ne']
  have h : SignWindow.lag f 1 = z * SignWindow.lag g 1 := by
    unfold z
    rw [← a,div_mul_cancel₀ _ q]
  rw [← not_iff_not,linear u v k q h]
  push_neg
  simp only [chain_eq p,a,z]

theorem complete (h : BasisChange U) (e : dot x x = 1)
    (p : SignWindow.lag (SignWindow.run U x) 1 ≠ 0)
    {d : ℕ} (b : Fintype.card X ≤ d) (q : 0 < d) :
    (∃ m, Direction U x m) ↔ ∃ i ≤ d, (chain (SignWindow.run U x) i).im ≠ 0 := by
  have u := SignWindow.clock h e
  have v := opposite h e
  have j := (check (m:=d+1) u v (SignWindow.mirror h e) p)
  simp only [Nat.lt_succ_iff] at j
  rw [← j,adjacent u v b q p]
  exact ⟨by rintro ⟨m,k⟩ z;exact adverse z m k,fun r => ⟨_,(adjacent u v b q p).mpr r⟩⟩

end ClockNetwork.NearSign
