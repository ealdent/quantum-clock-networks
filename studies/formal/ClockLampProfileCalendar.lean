import Formal.ClockLampProfileBin

/-!
Order is enforced on the actual time support. Labels assigned
to different bins are strictly separated, with any margin.
The residual goes in the earliest bin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

open Onset Onset.Past
def Separated (D : Rule levels a A) (g : A → Fin (n+1)) (z d : ℝ) :=
  (∀ i, D.time i < z) ∧ ∀ i j, g i < g j → D.time i + d < D.time j

theorem calendar (h : a ≠ 0) {t : A × Fin (n+1) → ℝ} (q : Hits R ε t) (e : 0 < ε)
    (f : ∀ i, t i < z) (m : ∀ i j, i.2 < j.2 → t i + d < t j)
    (l r : Draw (Fin (n+1))) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a ((A × Fin (n+1)) ⊕ Y)),
      Separated D (bin 0) z d ∧
      Carries (LampCut.delta B W R) (row B W R t) l r (LampOrbit.share ε)
        (LampCut.delta B W D) := by
  let x := LampCut.delta B W R
  let U := duplicate R (portion x l r)
  obtain ⟨b',g⟩ := (Set.finite_range t).bddBelow
  obtain ⟨Y,y,T,o⟩ := ancient (beats a) (min z (b'-d))
  let D := exactRule T (phases U) t h (complete U) (LampProfile.close R q _) e
  refine ⟨Y,y,D,⟨?_,?_⟩,?_⟩
  · rintro (i|i)
    · exact f i
    exact (o i).trans_le (min_le_left ..)
  · rintro (i|i) (j|j) u
    · exact m i j u
    · exact (not_lt_of_ge (Fin.zero_le _) u).elim
    · exact (lt_sub_iff_add_lt.mp ((o i).trans_le (min_le_right ..))).trans_le
        (g (Set.mem_range_self j))
    exact (lt_irrefl _ u).elim
  intro i j
  rw [factor]
  change LampOrbit.share ε * (R.prob i * (portion x l r i).prob j) *
    signal B W a (t (i,j)) = _
  unfold flux row x
  ring

end ClockNetwork.LampProfile
