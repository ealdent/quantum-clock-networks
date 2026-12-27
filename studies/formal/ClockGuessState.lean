import Formal.ClockSectorEntries

/-!
Scale the post-measurement operator by n. An orbit of these
operators will force a uniform first reading and make the scaling
exactly the normalization. The guessing probability retains the
unscaled weights.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped ComplexConjugate

abbrev Dial (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] := Meter n (Basis n q)

variable (p : ℝ) (P Q : Dial n q) (t : ZMod n)
def unscaled (p : ℝ) (P : Dial n q) (t : ZMod n) :=
  mix p (P.post t (joint false n q)) (P.post t (joint true n q))

def givenAt (p : ℝ) (P : Dial n q) (t : ZMod n) : Twin (Basis n q) :=
  fun x y => (n:ℂ)*unscaled p P t x y

def success (p : ℝ) (P Q : Dial n q) := ∑ t, (Q.outcome t (unscaled p P t)).re

def bottom (p : ℝ) (P : Dial n q) (t : ZMod n) := (n:ℂ)/2 *
  (p * P.effect t (travel false n q) (travel false n q) +
  (1-(p:ℂ))*P.effect t (travel true n q) (travel true n q))

def top (P : Dial n q) (t : ZMod n) := (n:ℂ)/2 * P.effect t (rest n q) (rest n q)

def crossAt (P : Dial n q) (b : Bool) (t : ZMod n) :=
  (n:ℂ)/2 * P.effect t (rest n q) (travel b n q)

variable (e : (n:ZMod q) ≠ 0)
theorem sector_form :
    givenAt p P t = sector (rest n q) (windings e) (bottom p P t)
      (p*top P t) ((1-(p:ℂ))*top P t) (p*crossAt P false t) ((1-(p:ℂ))*crossAt P true t) := by
  funext x y
  rw [givenAt,unscaled,mix,joint,joint,Meter.shared,Meter.shared,
    ← P.adjoint t (rest n q) (travel false n q),← P.adjoint t (rest n q) (travel true n q)]
  simp only [sector,branch,bottom,top,crossAt,windings,map_mul,map_sub,map_div₀,map_natCast,
    map_ofNat,map_one,Complex.conj_ofReal]
  ring

include e
theorem populations :
    let D := givenAt p P t
    element (rest n q) (rest n q) D = bottom p P t ∧
    element (travel false n q) (travel false n q) D = p * top P t ∧
    element (travel true n q) (travel true n q) D = (1-(p:ℂ))*top P t ∧
    component false D = p*crossAt P false t ∧
    component true D = (1-(p:ℂ))*crossAt P true t := by
  rw [sector_form p P t e]
  exact entries _ _ _ _ _ _ _ (stationary e).2 (orthogonal false e) (orthogonal true e)

theorem given_weight :
    (∑ j, Q.outcome j (givenAt p P t)) = bottom p P t + top P t := by
  have k : ∀ (D : Twin (Basis n q)), (∑ j, Q.outcome j D) = ∑ x, D x x := by
    intro D
    simp only [Meter.outcome]
    rw [sum_comm]
    simp [Q.total,dot,Meter.ket]
  have tr (g h : Wave n q) : ∑ x, projector g h x x = dot h g :=
    sum_congr rfl fun _ _ => mul_comm ..
  rw [k,sector_form p P t e]
  simp only [sector,windings,branch,sum_add_distrib,← mul_sum,tr,dot_self,
    (stationary e).2,(traveling false e).2,(traveling true e).2,
    orthogonal _ e,show dot (travel false n q) (rest n q) = 0 from disjoint (modes false e),
    show dot (travel true n q) (rest n q) = 0 from disjoint (modes true e),Complex.ofReal_one]
  ring

omit e in
theorem scaled_outcome (j : ZMod n) :
    Q.outcome j (givenAt p P t) = n * Q.outcome j (unscaled p P t) := by
  have d := Q.outcome_linear j (n:ℂ) 0 (unscaled p P t) (unscaled p P t)
  simpa only [zero_mul,add_zero] using d

end ClockNetwork.Resonance
