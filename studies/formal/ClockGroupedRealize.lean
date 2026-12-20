import Formal.ClockGroupedCalibrate

/-!
A single energy-conserving joint measurement realizes the diluted
target on all inputs. Its target may be any measurement respecting
the uncoupled part of the Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} {a : ℝ} (P : Bands K E)
variable {r : Reference Y} (T : Shift (fun i => a * E i) r Z)
variable (F : Operator X) (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
include f s c

theorem respects (M : Operator X) (b : Commute F M) :
    Commute (joined (F+(a:ℂ) • K) r.law) (meter P T M) := by
  have g : SymmetricOp (F+(a:ℂ) • K) := by
    intro u v
    simp only [LinearMap.add_apply,LinearMap.smul_apply,dot_add_r,Universal.dot_plus,
      dot_scale_r,dot_scale_l,Complex.conj_ofReal,f u v,s u v]
  exact pulled_commutes _ _ _ (joined F T.out) (joined_sym _ _ g r.herm)
    (joined_sym _ _ f T.herm) (conserves P T F f s c)
    (lift_commute _ _ _ _ b (Commute.zero_right _))

include P in
theorem measurement {m : ℕ} [NeZero m] (Q : ZMod m → Operator X)
    (p : POVM Q) (b : ∀ k, Commute F (Q k)) :
    implements (F+(a:ℂ) • K) r (fun k => mixed m T.visibility (Q k)) := by
  exact ⟨_,normalized_reading P T s _ (normalized P _ T.high Q p),
    fun k => respects P T F f s c _ (aligned P _ _ _ F f c (b k)),
    fun k => calibrated P T s (Q k) m⟩

end ClockNetwork.Grouped
