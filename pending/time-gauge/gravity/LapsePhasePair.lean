import LapsePhasePatch
import LapseBandEnergy

/-! # Pull the two actual normal operators back to the normalized phase -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400
variable {l m : R} (P : Patch l m)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Study R E)

open scoped Classical
/-- Matching of the two commutators on the same local variation,
irrespective of the existence of other normal operators. -/
def Matched (l m : R) (u : Study R E) : Prop :=
  ∀ p q, m*p = l*q → u.velocity m p = u.velocity l q

def pulled : Study R E where
  D := u.D
  ψ := u.ψ
  H n := if n = 1 then u.H l else u.H m
  F p := u.F (P.w*p)
  keeps p := u.keeps (P.w*p)

theorem primary : (pulled P u).H 1 = u.H l := if_pos rfl
theorem secondary : (pulled P u).H P.b = u.H m := if_neg P.varies

theorem primary_rate (p : R) : (pulled P u).velocity 1 p = u.velocity l (P.w*p) := by
  rw [Study.velocity,Study.hit,Study.base,primary]
  rfl

theorem secondary_rate (p : R) : (pulled P u).velocity P.b p = u.velocity m (P.w*p) := by
  rw [Study.velocity,Study.hit,Study.base,secondary]
  rfl

theorem local_pair (h : Matched l m u)
    (add : ∀ p q, u.velocity l (p+q) = u.velocity l p + u.velocity l q) :
    P.turn.Local (pulled P u) := by
  let f p := u.velocity l (P.w*p)
  have ha (p q : R) : f (p+q) = f p + f q := by unfold f; rw [mul_add,add]
  let D : R →+ E := ⟨⟨f, by
    have e := ha 0 0
    rw [add_zero] at e
    exact add_left_cancel ((add_zero _).trans e).symm⟩,ha⟩
  refine ⟨D,fun N hn p => ?_⟩
  rcases hn with rfl | ⟨i,rfl⟩
  · change (pulled P u).velocity 1 p = u.velocity l (P.w*(1*p))
    rw [one_mul,primary_rate]
  · change (pulled P u).velocity P.b p = u.velocity l (P.w*(P.b*p))
    rw [secondary_rate]
    exact h _ _ (P.align p)

def bracket (l m : R) (u : Study R E) (p q : R) :=
  realPair (u.hit l p) (u.hit m q) - realPair (u.hit m p) (u.hit l q)

theorem form (p q : R) :
    P.turn.form (pulled P u) 0 p q = bracket l m u (P.w*p) (P.w*q) := by
  rw [Cayley.form,show P.turn.L = 1 from rfl,show P.turn.M 0 = P.b from rfl]
  simp only [Study.hit,primary,secondary]
  rfl
#print axioms primary
#print axioms secondary
#print axioms primary_rate
#print axioms secondary_rate
#print axioms local_pair
#print axioms form

end ADM.LapseShell.Phase
