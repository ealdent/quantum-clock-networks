import Formal.ClockUniversalFamily

/-!
On arbitrary legal vectors a common detector agrees
with the measurement controlled by its initial responses.
In particular a sharp history has exactly one such response.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (e : Effect T) (p : Choice d) (r s : Y → ℂ)
def sharpState := prepare L.A L.B (Meter.ket p.1) (Meter.ket p.2)

theorem sharp_weight : weight (sharpState L p) = 1 :=
  (Offset.ground _ _ _ _ (ket_unit _) (ket_unit _)).1

theorem control_on_state (Q : Choice d → Operator Y) :
    controlled Q X (product (sharpState L p) s) = product (sharpState L p) (Q p s) := by
  funext z
  rw [at_control]
  by_cases g : p=z.1.1
  · simp [product,g]
  have a : p.1 ≠ z.1.1.1 ∨ p.2 ≠ z.1.1.2 :=
    or_iff_not_imp_left.mpr fun j k => g (Prod.ext (not_not.mp j) k)
  rcases a with a|a <;>
    simp [sharpState,product,Offset.prepare,encode,inputs,pairWave,Meter.ket,a]

include d2 t
theorem equivalent {u v : Space d X → ℂ} (a : Within L u) (b : Within L v) :
    dot (product u r) (T (product v s)) =
    dot (product u r) (controlled (response L T) X (product v s)) := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  have q := sharp_control L (response L T) (reference_only d2 L T t)
  rw [code_product,code_product,inner_expansion,inner_expansion]
  refine sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun j _ => congrArg _ ?_)
  change entry L T i.1 j.1 i.2 j.2 r s = entry L _ i.1 j.1 i.2 j.2 r s
  rw [classification L T d2 t,classification L _ d2 q,control_initial]

theorem history_mean :
    mean T (product (sharpState L p) r) = mean (response L T p) r := by
  have w : Within L (sharpState L p) := ⟨_,special L _⟩
  rw [mean,equivalent d2 L T t r r w w,control_on_state,dot_product,dot_self,sharp_weight,
    Complex.ofReal_one,one_mul]
  rfl

end ClockNetwork.Universal
