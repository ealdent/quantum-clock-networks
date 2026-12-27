import Formal.ClockLastFormCanonical

/-!
Changing the choice of step phase by a t-th root of unity rotates the residual phase by exactly that root.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

open LastWindow (left right)

omit [Fintype X] in
theorem combine (r w : ℂ) (f : ℕ → X → ℂ) :
    adjust r (adjust w f) = adjust (r*w) f := by
  funext i
  rw [adjust,adjust,adjust,mul_pow,smul_smul]

theorem twist (c : Split f t a b z) (p : 0 < a) (l : 0 < b)
    (r : Complex.normSq q = 1) (j : q^t = 1) : Split (adjust q f) t a b (q*z) := by
  refine ⟨?_,by rw [LastWindow.shifted,j,one_mul,c.echo],c.leak,c.norm,
    by rw [map_mul,r,c.unit,one_mul],?_,?_⟩
  · intro i i₀ i₁
    rw [LastWindow.shifted,c.gap i i₀ i₁,mul_zero]
  · have k : left (adjust q f) t a = left f t a := by
      rw [LastWindow.left,adjust,adjust,j,pow_zero,one_smul,one_smul]
      rfl
    have m : right (adjust q f) t a = q • right f t a := by
      rw [LastWindow.right,adjust,adjust,pow_succ,j,one_mul,pow_one,LastWindow.right,smul_sub,smul_comm q (a:ℂ)]
    rw [k,m,c.edge,smul_smul]
  rintro (e|e)
  · exact (p.ne' e).elim
  exact (l.ne' e).elim

theorem select (c : Coordinates f n w a b z) (p : 0 < a) (l : 0 < b)
    (u : Complex.normSq q = 1) (h : q^(n+1) = z^(n+1)) :
    ∃ v, Coordinates f n v a b q := by
  let r := q * conj z
  have e : Complex.normSq r = 1 := by rw [show r = q * conj z from rfl,
    map_mul,Complex.normSq_conj,c.law.unit,u,one_mul]
  have y : r^(n+1)=1 := by
    unfold r
    rw [mul_pow,h,← map_pow,mul_comm,LastWindow.cancel c.law.unit]
  have m : r*z=q := by
    have g : conj z*z=1 := by simpa using LastWindow.cancel c.law.unit 1
    rw [show r = q * conj z from rfl,mul_assoc,g,mul_one]
  have d := twist c.law p l e y
  rw [combine,m] at d
  exact ⟨_,c.source,by rw [map_mul,e,c.phase,one_mul],c.first,d⟩

end ClockNetwork.LastForm
