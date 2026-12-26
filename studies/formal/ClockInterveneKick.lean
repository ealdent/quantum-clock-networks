import Formal.ClockInterveneLogReports

/-! The two possible roles of the answer bit. At one excitation it
records a comparison. Outside that sector the answer is a random bit.
One can mark either kind of bit, both, or neither. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def active (x : Pair) : Bool := x.1 ^^ x.2

/-- Which value a further one-bit record would copy. -/
def tag (info coin : Bool) (u : Lab) : Bool := u.2 && (if active u.1 then info else coin)

def jump (info : Bool) (x : Pair) : Pair :=
  if active x && info then flip x else x

def exitLab (info coin : Bool) (x : Pair) : Lab :=
  (jump info x, !active x && coin)

theorem mark_cost (info coin : Bool) (p : Pair) :
    energy (exitLab info coin p).1 = energy p := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> cases info <;>
    norm_num [exitLab,jump,active,flip,energy,sumLaw,charge]

set_option maxHeartbeats 2000000 in
theorem integer_kick : ∀ (info coin : Bool) (p : Pair) (j : Lab),
    (∑ t, raw (p,false) t * pm (tag info coin t) * raw j t) =
      if j = exitLab info coin p then 2 else 0 := by decide +kernel

def back (a info coin : Bool) (p : Pair) (j : Lab) :=
  ∑ t, contact a (p,false) t * sgn (tag info coin t) * conj (contact a j t)

def kickPhase (a info : Bool) (p : Pair) :=
  turn a p.1 * conj (turn a (jump info p).1)

/-- Write the answer, apply a phase flip controlled by the chosen
tag, then run the actual inverse local gate. -/
theorem kick (a info coin : Bool) (p : Pair) (j : Lab) :
    back a info coin p j =
      if j = exitLab info coin p then kickPhase a info p else 0 := by
  have m : back a info coin p j = turn a p.1 * conj (turn a j.1.1) / 2 *
      (↑(∑ t, raw (p,false) t * pm (tag info coin t) * raw j t) : ℂ) := by
    rw [back,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have e (s : Bool) : (pm s:ℂ) = sgn s := by cases s <;> simp [pm,sgn]
    rw [mul_right_comm,contact_product,Int.cast_mul,Int.cast_mul,Int.cast_mul,e]
    ring
  rw [m,integer_kick]
  split
  · next h => subst j; simp [kickPhase,exitLab]
  · simp

theorem clean (a : Bool) (p : Pair) (j : Lab) :
    back a false false p j = if j = (p,false) then 1 else 0 := by
  simp [kick,kickPhase,exitLab,jump,turn_norm]

theorem kick_norm (a info : Bool) (p : Pair) :
    kickPhase a info p * conj (kickPhase a info p) = 1 := by
  simp only [kickPhase,map_mul,starRingEnd_self_apply]
  rw [mul_mul_mul_comm,mul_comm (conj _),turn_norm,turn_norm,one_mul]

end ClockNetwork.Intervene.PairTest
