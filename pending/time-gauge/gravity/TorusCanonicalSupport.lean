import TorusCanonicalPhysical

/-! # Disjoint detectors commute and each calibration preserves the support algebra. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


variable {A B : Finset Site} {P Q : End} {p q : Site → ℂ}

/-- Bounded neutral operations on disjoint sets of wave pairs commute. -/
theorem separate (hp : Supported A P) (hq : Supported B Q) (h : Disjoint A B) :
    Commute P Q := by
  obtain ⟨F,hF,f⟩ := hp
  obtain ⟨G,hG,g⟩ := hq
  have e : Commute F G := by
    apply SlotAlgebra.commute (fun j => ∀ i ∈ A, ∀ d : Bool, j ≠ .inr (i,d)) f
    intro j hj
    push Not at hj
    obtain ⟨i,hi,d,rfl⟩ := hj
    apply g
    intro k hk b hb
    cases hb
    exact Finset.disjoint_left.mp h hi hk
  suffices P*Q = Q*P from this
  apply ContinuousLinearMap.ext; intro x
  apply Subtype.ext
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hF,hG,hG,hF]
  exact DFunLike.congr_fun e.eq x.val

theorem Acts.direct (h : Acts U A p q) :
    Supported A h.good.restrict.toContinuousLinearEquiv.toContinuousLinearMap :=
  ⟨U.toContinuousLinearEquiv.toContinuousLinearMap,fun _ => rfl,fun j hj =>
    Implement.fixes_of_actions (fun x => (h.good.domain x).mpr)
      (h.outside j hj).lower (h.outside j hj).raise⟩

theorem Acts.backward (h : Acts U A p q) :
    Supported A h.good.restrict.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  ⟨U.symm.toContinuousLinearEquiv.toContinuousLinearMap,fun _ => rfl,fun j hj =>
    Implement.fixes_of_actions (fun x => (h.good.inv.domain x).mpr)
      ((h.outside j hj).inv h.good).lower ((h.outside j hj).inv h.good).raise⟩

theorem Acts.preserves (h : Acts U A p q) (hp : Supported A P) :
    Supported A (observe h.good.restrict P) := (h.backward.mul hp).mul h.direct

theorem Acts.installs (h : Acts U A p q) (hp : Supported A P) :
    Supported A (observe h.good.restrict.symm P) := (h.direct.mul hp).mul h.backward

#print axioms separate
#print axioms Acts.direct
#print axioms Acts.backward
#print axioms Acts.preserves
#print axioms Acts.installs

end ADM.Quantum.Osgood.Quadratic.Canonical
