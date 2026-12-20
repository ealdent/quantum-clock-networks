import Formal.ClockStationaryClock

/-!
An isometric encoding preserves the energy distribution on the
system if the local energy intertwines. Two moments already force
this equality when both operators are Hermitian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness Selection

variable (V : Offset.Map X Y) {J : Operator Y}
def moments (V : Offset.Map X Y) (H : Operator X) (J : Operator Y) :=
  (∀ u, mean J (V u) = mean H u) ∧
  (∀ u, mean (J*J) (V u) = mean (H*H) u)

theorem preserve (h : ∀ u, weight (V u) = weight u) (s : SymmetricOp H) (t : SymmetricOp J) :
    moments V H J ↔ ∀ u, V (H u) = J (V u) := by
  constructor
  · rintro ⟨l,r⟩ u
    have q := l (u+H u)
    rw [map_add,polarization J t,polarization H s,l,l,real_symmetric J t (V (H u)),
      s u (H u),dot_self,Complex.ofReal_re] at q
    have k := r u
    rw [mean,mean,Module.End.mul_apply,Module.End.mul_apply,t,s,dot_self,dot_self,
      Complex.ofReal_re,Complex.ofReal_re] at k
    apply sub_eq_zero.mp
    apply (weight_zero _).mp
    rw [Storage.diff,h,k,← dual,Complex.conj_re]
    linarith only [q]
  intro u
  constructor
  · intro v; rw [mean,← u,mixed_form V h,mean]
  intro v
  rw [mean,Module.End.mul_apply,← u,← u,mixed_form V h,mean,Module.End.mul_apply]

end ClockNetwork.Stationary
