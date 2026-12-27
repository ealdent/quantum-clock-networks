import Formal.ClockApparatusLimit
import Formal.ClockApparatusEnsemble

/-!
One reference works for all the effects calibrated
after classical averaging. A mixture of sharp energies
cannot help even if the observer knows the label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

open Flag Offset
variable {d m : ℕ} [NeZero d] [NeZero m]
variable (f : I → Reference Y) (w : I → ℂ) (h : weight w = 1)
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (Q : Meter m (Window d))

def averaged :=
  ∀ i, average (system φ ψ P a) f w (Flag.lift (effect Q i) _)

variable (u : averaged f w a φ ψ P Q)
include u

theorem reduction : permitted (pooled f w h) a φ ψ P Q :=
  fun i => pooled_effect _ f w h _ (u i)

include h in
theorem incoherent (s : SymmetricOp G) (g : a ≠ 0)
    (z : ∀ i, (f i).variance = 0) (i : ZMod m) :
    ∃ c : ℂ, ∀ v, effect Q i v = c • v := by
  have l : (pooled f w h).variance = 0 := by simp [pool_variance,z]
  exact powerless (pooled f w h) a φ ψ P s g l Q (reduction f w h a φ ψ P Q u) i

include h in
theorem mixed_event (p : Offset.Top) (s : SymmetricOp G) (g : a ≠ 0)
    (k : weight φ = 1) (l : weight ψ = 1) (η : ℝ) {b : ℝ} (hb : 0 ≤ b) (v : b ≤ 1)
    (i : ZMod m) (x z y : ZMod d) (n : x ≠ z) :
    eventCharge a η b ≤
    (b*factor η/5 - |impact (left P d) (right P d) η x z y b Q i|) *
      ((a*p.level/2)^2 + ∑ j, Complex.normSq (w j)*(f j).variance) := by
  rw [← pool_variance f w h]
  apply event_cost (pooled f w h) p a φ ψ P s k l η g hb v Q (reduction f w h a φ ψ P Q u)
    i x z y n
  simp

omit u in
include h in
theorem mixed_guess (p : Offset.Top) (s : SymmetricOp G) (g : a ≠ 0)
    (k : weight φ = 1) (l : weight ψ = 1) (η : ℝ) {b : ℝ} (hb : 0 ≤ b) (v : b ≤ 1)
    (M : Meter d (Window d)) (t : averaged f w a φ ψ P M) (y : ZMod d) :
    charge a η d b ≤
    (Flag.optimum d η b - Flag.guess M η (left P d) (right P d) y b) *
      ((a*p.level/2)^2 + ∑ j, Complex.normSq (w j)*(f j).variance) := by
  rw [← pool_variance f w h]
  apply guess_cost (pooled f w h) p a φ ψ P s k l M (reduction f w h a φ ψ P M t) η g hb v y
  simp

end ClockNetwork.Apparatus
