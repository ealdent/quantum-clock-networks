import TorusCanonicalPulse

/-! # Composition and the only implementation ambiguity on the full Hilbert space. -/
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


/-- Rotation or squeezing data on a finite list of wave pairs, including
identities on every spectator and both directions of domain preservation. -/
structure Acts (U : Motion) (A : Finset Site) (p q : Site → ℂ) : Prop where
  good : Admissible U
  rows : ∀ i ∈ A, Row U i (p i) (q i)
  outside : ∀ j, (∀ i ∈ A, ∀ d : Bool, j ≠ .inr (i,d)) → Leaves U j

variable {A : Finset Site} {p q g l : Site → ℂ}

theorem Acts.mul (h : Acts U A p q) (k : Acts V A g l) : Acts (U.trans V) A
    (fun i => g i*p i+l i*conj (q i)) (fun i => g i*q i+l i*conj (p i)) where
  good := h.good.thenDo k.good
  rows i hi := (h.rows i hi).thenDo (k.rows i hi) h.good
  outside j hj := (h.outside j hj).thenDo (k.outside j hj) h.good

theorem Acts.phase (h : Acts U A p q) (k : Acts V A p q) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • V x := by
  refine Implement.same_action (fun x => (h.good.domain x).mpr)
    (fun x => (k.good.inv.domain x).mpr) ?_ ?_
  · intro j x hx
    by_cases hj : ∀ i ∈ A, ∀ d : Bool, j ≠ .inr (i,d)
    · rw [(h.outside j hj).lower x hx,(k.outside j hj).lower x hx]
      simp
    push Not at hj
    obtain ⟨i,hi,d,rfl⟩ := hj
    rw [(h.rows i hi).lower d x hx,(k.rows i hi).lower d x hx]
    simp
  · intro j x hx
    by_cases hj : ∀ i ∈ A, ∀ d : Bool, j ≠ .inr (i,d)
    · rw [(h.outside j hj).raise x hx,(k.outside j hj).raise x hx]
      simp
    push Not at hj
    obtain ⟨i,hi,d,rfl⟩ := hj
    rw [(h.rows i hi).raise d x hx,(k.rows i hi).raise d x hx]
    simp

theorem Acts.stable (h : Acts U A p q) (i : Site) (hi : i ∉ A) (d : Bool) :
    Leaves U (.inr (i,d)) := by
  apply h.outside
  intro m hm b hb
  cases hb
  exact hi hm

theorem Row.after (h : Row U i a b) (k : ∀ d : Bool, Leaves V (.inr (i,d)))
    (hu : Admissible U) : Row (U.trans V) i a b := by
  simpa using h.thenDo (Row.of_leaves k) hu

theorem Row.before (h : Row V i a b) (k : ∀ d : Bool, Leaves U (.inr (i,d)))
    (hu : Admissible U) : Row (U.trans V) i a b := by
  simpa using (Row.of_leaves k).thenDo h hu

theorem acts_many (A : Finset Site) (d : Site → ℝ) (t : ℝ) :
    ∃ U, Acts U A (fun i => sendA (d i) t) (fun i => sendB (d i) t) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨LinearIsometryEquiv.refl ℂ Space,⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩,
      fun _ hi => (Finset.notMem_empty _ hi).elim,fun _ _ => ⟨by intros; rfl,by intros; rfl⟩⟩
  | @insert i A hi ih =>
    obtain ⟨V,hv⟩ := ih
    obtain ⟨U,hu,hr,hl⟩ := act i (d i) t
    refine ⟨U.trans V,hu.thenDo hv.good,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact hr.after (hv.stable _ hi) hu
      apply (hv.rows j h).before _ hu
      intro b
      apply hl
      intro b' e
      cases e
      exact hi h
    · intro j hj
      exact (hl _ (hj i (Finset.mem_insert_self ..))).thenDo
        (hv.outside _ (fun m hm => hj m (Finset.mem_insert_of_mem hm))) hu

#print axioms Acts.mul
#print axioms Acts.phase
#print axioms Acts.stable
#print axioms Row.after
#print axioms Row.before
#print axioms acts_many

end ADM.Quantum.Osgood.Quadratic.Canonical
