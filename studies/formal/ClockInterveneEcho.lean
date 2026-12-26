import Formal.ClockInterveneEchoLocal
import Formal.ClockInterveneQuadratures

/-! Repeat the same experiment with new pointers. The old pointers stay
in the room. The entries below act on input matrix units |p⟩⟨q|. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def readBit (c r : Bool) (p q : Pair) :=
  turn c p.1 * conj (turn c q.1) * meter r q p

theorem read_formula (c r : Bool) (p q : Pair) :
    readBit c r p q = (diagOne p q + sgn r * probe c p q)/2 := by
  by_cases e : p = q
  · subst q
    simp only [readBit,meter,probe,turn_norm,one_mul]
  simp only [readBit,meter,probe,diagOne,if_neg e,if_neg (Ne.symm e)]
  ring

def reread (c r : Bool) (i j : Lab) :=
  if i.2 = j.2 then readBit c r i.1 j.1 else 0

theorem reread_entry (c r : Bool) (i j : Lab) :
    reread c r i j = (diagOne i j + sgn r * testAgain c i j)/2 := by
  rcases i with ⟨p,m⟩
  rcases j with ⟨q,n⟩
  by_cases h : m = n <;> simp [reread,read_formula,diagOne,testAgain,h]
  by_cases e : p = q <;> simp [e]

def response (a c info coin r : Bool) (p q : Pair) :=
  pullBack a info coin p q (reread c r)

theorem response_rule (a c info coin r : Bool) (p q : Pair) :
    response a c info coin r p q =
      if info && (a ^^ c) then diagOne p q / 2 else readBit c r p q := by
  have t : response a c info coin r p q =
      (pullBack a info coin p q diagOne +
        sgn r * pullBack a info coin p q (testAgain c))/2 := by
    simp only [response,pullBack,reread_entry,div_eq_mul_inv,← sum_add_distrib,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [t,trace_back,second_read,read_formula]
  split <;> simp

theorem responses_add (a c info coin : Bool) (p q : Pair) :
    response a c info coin false p q + response a c info coin true p q = diagOne p q := by
  simp only [response_rule,read_formula]
  split <;> norm_num [sgn]
  ring

def echoEntry (x y m f : Pair) (r s : Bool) (i j : Box) :=
  response x.1 y.1 m.1 f.1 r (alice i) (alice j) *
    response x.2 y.2 m.2 f.2 s (bob i) (bob j)

def breaks (x y m : Pair) :=
  (m.1 && (x.1 ^^ y.1)) || (m.2 && (x.2 ^^ y.2))

theorem untouched {x y m : Pair} (h : breaks x y m = false) (f : Pair)
    (r s : Bool) (i j : Box) :
    echoEntry x y m f r s i j = phase y.1 y.2 i.1 * conj (phase y.1 y.2 j.1) *
      detector r s j i := by
  simp only [breaks,Bool.or_eq_false_iff] at h
  simp only [echoEntry,response_rule,h.1,h.2,Bool.false_eq_true,if_false,
    readBit,detector,alice,bob,phase,map_mul]
  ring

theorem lost {x y m : Pair} (h : breaks x y m = true) (f : Pair) (i j : Box) :
    echoEntry x y m f false false i j + echoEntry x y m f true true i j = diagOne j i / 2 := by
  rw [show diagOne j i = diagOne i j by simp [diagOne,eq_comm],← both_diag]
  simp only [breaks,Bool.or_eq_true] at h
  unfold echoEntry
  rcases h with h | h
  · rw [response_rule x.1,response_rule x.1,if_pos h,if_pos h,← mul_add,responses_add]
    ring
  rw [response_rule x.2,response_rule x.2,if_pos h,if_pos h,← add_mul,responses_add]
  ring

def echoRate (ρ : Table Box) (x y m f : Pair) :=
  (∑ i, ∑ j, ρ i j *
    (echoEntry x y m f false false i j + echoEntry x y m f true true i j)).re

theorem echo_law {ρ : Table Box} (n : State ρ) (x y m f : Pair) :
    echoRate ρ x y m f = if breaks x y m then 1/2 else rates ρ y.1 y.2 := by
  unfold echoRate
  cases h : breaks x y m
  · simp only [untouched h,rates,rate,weight,set,agreement,Pi.add_apply,
      Bool.false_eq_true,if_false]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [lost h,if_true,div_eq_mul_inv,← mul_assoc,← sum_mul,diag_sum,n.one]
  norm_num

theorem response_energy (a c info coin r : Bool) :
    Invariant energy (response a c info coin r) := by
  intro p q h
  have k : p ≠ q := fun g => h (congrArg energy g)
  simp [response_rule,diagOne,k,readBit,meter_fixed r q p (Ne.symm h)]

theorem echo_energy (x y m f : Pair) (r s : Bool) :
    Invariant whole (echoEntry x y m f r s) := by
  intro i j h
  rw [local_total,local_total] at h
  by_cases e : energy (alice i) = energy (alice j)
  · have b : energy (bob i) ≠ energy (bob j) := by simpa [e] using h
    rw [echoEntry,response_energy _ _ _ _ s _ _ b,mul_zero]
  rw [echoEntry,response_energy _ _ _ _ r _ _ e,zero_mul]

def echoCount (ρ : Table Box) (x y m f : Pair) (r s : Bool) :=
  ∑ i, ∑ j, ρ i j * echoEntry x y m f r s i j

/-- A single change of source suffices for *all* the initial answers and
for all the answers obtained after a reversal. No independence between
the clock pair and meter pair is imposed on the alternative. -/
theorem echo_shadow {ρ : Table Box} (n : State ρ) :
    ∃ σ, State σ ∧ Invariant whole σ ∧
      (∀ a b r s, count σ a b r s = count ρ a b r s) ∧
      ∀ x y m f r s, echoCount σ x y m f r s = echoCount ρ x y m f r s := by
  refine ⟨cut whole ρ,cut_state _ n,fixed _ _,same_counts ρ,?_⟩
  intro x y m f r s
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : whole i = whole j
  · simp [cut,h]
  simp [echo_energy x y m f r s i j h]

end ClockNetwork.Intervene.PairTest
