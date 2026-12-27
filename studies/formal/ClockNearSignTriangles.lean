import Formal.ClockNearSignChain

/-!
If the first d rays have no orthogonal pairs, finitely many triples sharing an adjacent pair suffice. A zero intermediate lag is precisely where the induction could lose information.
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

theorem attach (f : ℕ → X → ℂ) (i : ℕ) :
    chain f i * triangle f i 1 =
      chain f (i+1) * (Complex.normSq (SignWindow.lag f i) : ℂ) := by
  rw [chain,chain,LateSign.triangle,Complex.normSq_eq_conj_mul_self,pow_succ]
  ring

theorem propagate (r : SignWindow.lag f i ≠ 0) (k : (chain f i).im = 0)
    (p : (triangle f i 1).im = 0) : (chain f (i+1)).im = 0 := by
  have e := congrArg Complex.im (attach f i)
  simp only [Complex.mul_im,k,p,Complex.ofReal_im,Complex.ofReal_re,mul_zero,
    zero_mul,zero_add,add_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (Complex.normSq_pos.mpr r).ne'

theorem triangles (u : Orbit f) (v : Orbit g) (e : Mirror f g) (p : SignWindow.lag f 1 ≠ 0)
    (w : ∀ i, i+1 < m → SignWindow.lag f i ≠ 0) :
    Window f g m ↔ ∃ i, i+1 < m ∧ (triangle f i 1).im ≠ 0 := by
  refine ⟨fun t => ?_,by rintro ⟨i,q,b⟩;exact LateSign.reveal u v e q b⟩
  by_contra s
  push_neg at s
  obtain ⟨i,l,r⟩ := (check u v e p).mp t
  apply r
  clear r
  induction i with
  | zero => rw [chain,SignWindow.lag,SignWindow.lag,u.normal,pow_zero,map_one,mul_one,Complex.one_im]
  | succ i ih => exact propagate (w i l) (ih (by omega)) (s i l)

end ClockNetwork.NearSign
