import TorusCanonicalSupport

/-! # Consistent physical operations from local canonical data alone. -/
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


variable {A B : Finset Site} {P : End} {p q : Site → ℂ}

theorem relative_on (hu : Admissible U) (hv : Admissible V)
    (h : Row U i a b) (k : Row V i a b) (d : Bool) :
    SlotAlgebra.fixes (Implement.asOp (V.symm.trans U)) (.inr (i,d)) := by
  apply Implement.Weak.fixes
  refine Implement.relative (fun x => (hu.domain x).mpr)
    (fun x => (hv.inv.domain x).mpr) ?_ ?_
  · intro x hx
    rw [h.lower d x hx,k.lower d x hx]
    simp
  · intro x hx
    rw [h.raise d x hx,k.raise d x hx]
    simp

theorem observe_on (hu : Admissible U) (hv : Admissible V) (hp : Supported A P)
    (h : ∀ i ∈ A, Row U i (p i) (q i)) (k : ∀ i ∈ A, Row V i (p i) (q i)) :
    observe hu.restrict P = observe hv.restrict P := by
  obtain ⟨F,hF,f⟩ := hp
  have e : Commute F (Implement.asOp (V.symm.trans U)) := by
    apply SlotAlgebra.commute (fun j => ∀ i ∈ A, ∀ d : Bool, j ≠ .inr (i,d)) f
    intro j hj
    push Not at hj
    obtain ⟨i,hi,d,rfl⟩ := hj
    exact relative_on hu hv (h i hi) (k i hi) d
  refine ContinuousLinearMap.ext fun x => ?_
  apply hu.restrict.injective
  rw [observe_apply,observe_apply,LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [hF,hu.restrict_apply,hu.restrict_apply,←hv.restrict_inv,hv.inv.restrict_apply,hF,
    hv.restrict_apply]

  have r := DFunLike.congr_fun e.eq (V x.val)
  change F (U (V.symm (V x.val))) = U (V.symm (F (V x.val))) at r
  rwa [V.symm_apply_apply] at r

theorem Acts.agree (h : Acts U A p q) (k : Acts V B p q)
    (hp : Supported A P) (hi : A ⊆ B) :
    observe h.good.restrict P = observe k.good.restrict P :=
  observe_on h.good k.good hp h.rows fun i he => k.rows i (hi he)

theorem Acts.agree_inv (h : Acts U A p q) (k : Acts V B p q)
    (hp : Supported A P) (hi : A ⊆ B) :
    observe h.good.restrict.symm P = observe k.good.restrict.symm P := by
  apply (observe_move k.good.restrict _ _).mp
  rw [← h.agree k (h.installs hp) hi,observe_inv]

#print axioms relative_on
#print axioms observe_on
#print axioms Acts.agree
#print axioms Acts.agree_inv

end ADM.Quantum.Osgood.Quadratic.Canonical
