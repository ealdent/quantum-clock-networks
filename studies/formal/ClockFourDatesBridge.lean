import Formal.ClockFourDatesPhase

/-!
Exactly how much of the triangle survives when there is one off-center date on each side. The cycle vanishes if a step between the internal dates is too short.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)


def span (s t i j : ℕ) : Fin 4 → ℕ := ![s,s+i,s+2*t,s+(t+j)]

def scale (a b : ℝ) (i j : ℕ) : ℝ :=
  if j < i then 0 else b^2*|factor a b (j-i)|

theorem small (h : a^2+b^2=1) (i j : ℕ) : scale a b i j ∈ Set.Icc 0 1 := by
  unfold scale
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨by positivity,mul_le_one₀ (by nlinarith [sq_nonneg a])
    (abs_nonneg _) (bounded h _)⟩

theorem product (u : Orbit f) (p : i < t) (s j : ℕ) :
    loopValue cross (f ∘ span s t i j) =
      (SignWindow.lag f (2*t-i)*SignWindow.lag f (t+j))*
        conj (SignWindow.lag f (2*t)*dot (f i) (f (t+j))) := by
  rw [four]
  change (dot (f (s+i)) (f (s+2*t))*dot (f s) (f (s+(t+j)))) *
    conj (dot (f s) (f (s+2*t))*dot (f (s+i)) (f (s+(t+j)))) = _
  rw [u.shift,SignWindow.stationary u,SignWindow.stationary u,u.shift,
    show dot (f i) (f (2*t)) = SignWindow.lag f (2*t-i) by
      simpa only [show i+(2*t-i)=2*t by omega] using SignWindow.stationary u i (2*t-i)]

theorem crossing (c : Coordinates f n w a b z) (q : Gap f (n+1))
    (p : 0 < i) (h : i < n+1) (e : j < n+1) (s : ℕ) :
    amplitude (f ∘ span s (n+1) i j) cross =
      scale a b i j * |(triangle f (n+1) (n+1)).im| := by
  rw [SparseCycle.amplitude,product c.source h,scale]
  rcases lt_or_ge j i with r|r
  · rw [if_pos r,LastWindow.quiet c.source q (by omega : i < n+1+j)
      (by omega),mul_zero,map_zero,mul_zero,Complex.zero_im,abs_zero,zero_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
  have y : dot (f i) (f (n+1+(i+k))) = SignWindow.lag f (n+1+k) := by
    rw [show n+1+(i+k)=i+(n+1+k) by omega,SignWindow.stationary c.source]
  rw [if_neg (by omega),Nat.add_sub_cancel_left,y,signal c p e,abs_mul,abs_mul,abs_of_nonneg
      (sq_nonneg b)]

end ClockNetwork.FourDates
