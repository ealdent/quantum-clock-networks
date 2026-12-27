import Formal.ClockInterveneSilent
import Formal.ClockInterveneLadderRead
import Formal.ClockInterveneExactSize

/-! Two independent entangled pairs with opposite spectra. Each site performs one yes-or-no test of its own clock and meter. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
open scoped Classical
open Bridge Harmonics
variable {m l : ℕ}
abbrev Port (m : ℕ) := Duo (Fin m)
def P (x : Port m) := (x.1.val:ℝ)
def Q (x : Port m) := (x.2.val:ℝ)
def F : Port m → ℝ := -(P+Q)
def tick (m : ℕ) : ℝ := 2/(m:ℝ)
def target (m : ℕ) : Table (Port m) := outer wavePair
def asks (m : ℕ) (b : Bool) := if b then target m else diagOne - target m

variable [NeZero m]

theorem implements : Ladder.projector (0 : Fin m) = target m := by
  funext x y
  simp [Ladder.projector,Ladder.vector,Ladder.χ,Ladder.mode,Pulse.wave,target,outer]

theorem valid : Binary (target m) := by
  have h := (Ladder.probeAll m m).binary {Sum.inl 0}
  simpa only [Detector.event,sum_singleton,Ladder.probeAll,Ladder.effects,implements] using h

theorem answers (b : Bool) : Positive (asks m b) := by
  cases b
  · exact valid.no
  exact valid.yes

omit [NeZero m] in
theorem respects (b : Bool) : Invariant (fun x : Port m => P x - Q x) (asks m b) := by
  intro i j h
  have v : i ≠ j := fun e => h (by rw [e])
  have a : ¬ (i.1 = i.2 ∧ j.1 = j.2) := by
    rintro ⟨p,q⟩
    simp [P,Q,p,q] at h
  by_cases k : i.1 = i.2
  · have w : j.1 ≠ j.2 := fun y => a ⟨k,y⟩
    cases b <;> simp [asks,target,wavePair,outer,w,diagOne,v]
  cases b <;> simp [asks,target,wavePair,outer,k,diagOne,v]

/-- The two local factors act on different sites. The reindexing
puts the clocks first for the comparison with a stationary delivery. -/
def response (m : ℕ) [NeZero m] : Detector (Four (Fin m)) Pair where
  E y := port order.symm (tensor (asks m y.1) (asks m y.2))
  pos y := lift_pos (times_pos (lift_pos (answers y.1) Prod.fst)
    (lift_pos (answers y.2) Prod.snd)) order.symm
  full := by
    funext x y
    rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
    have h : diagOne x y =
        diagOne (order.symm x).1 (order.symm y).1 *
        diagOne (order.symm x).2 (order.symm y).2 := by
      rw [show diagOne x y = diagOne (order.symm x) (order.symm y) by simp [diagOne]]
      generalize order.symm x = i
      generalize order.symm y = j
      by_cases d : i.1 = j.1 <;> simp [diagOne,Prod.ext_iff,d]
    rw [h]
    simp only [port,Pi.add_apply,tensor,withProgram,asks,if_true,Bool.false_eq_true,
      if_false,Pi.sub_apply]
    ring

theorem fixed : conserving (sumLaw (P + Q) F) (response m) := by
  intro b i j h
  apply tensor_fixed (respects b.1) (respects b.2) (order.symm i) (order.symm j)
  intro e
  apply h
  simp only [sumLaw,P,Q,F,Pi.add_apply,Pi.neg_apply,order,Equiv.coe_fn_symm_mk] at e ⊢
  linarith

def proposed (m : ℕ) [NeZero m] (q : Question l) :=
  Bridge.law P Q (response m) (target m) (target m) (tick m) q
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
