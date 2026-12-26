import Formal.ClockUniversalClassification

/-!
A single normalized measurement can return the exact
ordered pair on all sharp preparations. This construction
reads the input registers themselves.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Witness
def yesAt (Y : Type) (p q : Choice d) : Operator Y := if q=p then 1 else 0
def labels (X Y : Type) (p : Choice d) := controlled (yesAt Y p) X

variable (L : Model d X Y) (p q : Choice d) (r : Y → ℂ)
theorem label_effect : Effect (labels X Y p) := by
  apply control_effect
  intro q
  rw [yesAt]
  split
  · exact ⟨fun _ _ => rfl,fun u => by simp [mean,dot_self,weight_nn],
      fun u => by simp [mean,dot_self]⟩
  exact ⟨zero_sym,fun _ => by simp [mean,dot],fun u => by simpa [mean,dot] using weight_nn u⟩

omit [Fintype X] [Fintype Y] [NeZero d] in
theorem label_action (u : Space d X × Y → ℂ) (z : Space d X × Y) :
    labels X Y p u z = if z.1.1=p then u z else 0 := by
  change yesAt Y p z.1.1 (fun t => u (z.1,t)) z.2 = _
  rw [yesAt]
  split <;> rfl

omit [Fintype X] [Fintype Y] in
theorem exhaustive : ∑ p : Choice d, labels X Y p = 1 := by
  apply LinearMap.ext
  intro u
  funext z
  simp [LinearMap.sum_apply,sum_apply,label_action]

theorem allowed : Commute (jointLaw L (Meter.ket q.1) (Meter.ket q.2)) (labels X Y p) := by
  apply control_allowed L
  intro v
  rw [yesAt]
  split
  · exact Commute.one_right _
  exact Commute.zero_right _

theorem perfect (h : weight r = 1) :
    mean (labels X Y p) (product (prepare L.A L.B (Meter.ket q.1) (Meter.ket q.2)) r) =
      if q=p then 1 else 0 := by
  let u := product (prepare L.A L.B (Meter.ket q.1) (Meter.ket q.2)) r
  have a : weight u = 1 := by
    rw [mass_product,h,mul_one]
    exact (Offset.ground _ _ _ _ (ket_unit _) (ket_unit _)).1
  have b : labels X Y p u = if q=p then u else 0 := by
    funext z
    rw [label_action]
    by_cases g : z.1.1=q
    · rw [g]
      split <;> rfl
    have w : u z = 0 := by
      have t : q.1 ≠ z.1.1.1 ∨ q.2 ≠ z.1.1.2 :=
        or_iff_not_imp_left.mpr fun j k => g (Prod.ext (not_not.mp j) k).symm
      rcases t with t|t <;>
        simp [u,product,Offset.prepare,encode,inputs,pairWave,Meter.ket,t]
    split_ifs <;> simp [w]
  change mean _ u = _
  rw [mean,b]
  split
  · rw [dot_self,a,Complex.ofReal_re]
  simp [dot]

end ClockNetwork.Universal
