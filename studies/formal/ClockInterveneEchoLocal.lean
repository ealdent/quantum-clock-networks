import Formal.ClockInterveneLeave

/-! Read the clock again with a fresh pointer after reversing the first
contact. A retained record of an informative vote matters at right angles.
A copy of a random fallback vote never changes the comparison. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def probe (c : Bool) (p q : Pair) :=
  turn c p.1 * conj (turn c q.1) * compareEntry q p

def testAgain (c : Bool) (i j : Lab) :=
  if i.2 = j.2 then probe c i.1 j.1 else 0

def pullBack (a info coin : Bool) (p q : Pair) (F : Table Lab) :=
  ∑ i, ∑ j, channel a info coin p q i j * F i j

def activeTerm (a info coin : Bool) (p q : Pair) (F : Table Lab) :=
  kickPhase a info p * conj (kickPhase a info q) *
    F (exitLab info coin p) (exitLab info coin q)

theorem sum_kick (a info coin : Bool) (p q : Pair) (F : Table Lab) :
    (∑ i, ∑ j, back a info coin p i * conj (back a info coin q j) * F i j) =
      activeTerm a info coin p q F := by
  simp only [kick,ite_mul,zero_mul,apply_ite (⇑(conj : ℂ →+* ℂ)),map_zero,mul_ite,mul_zero]
  rw [sum_eq_single (exitLab info coin p)]
  · simp [activeTerm]
  · intro i _ h
    simp [h]
  · simp

theorem average_back (a info coin : Bool) (p q : Pair) (F : Table Lab) :
    pullBack a info coin p q F =
      (F (p,false) (q,false) + activeTerm a info coin p q F)/2 := by
  have t : activeTerm a false false p q F = F (p,false) (q,false) := by
    simp [activeTerm,exitLab,kickPhase,jump,turn_norm]
  rw [← t,← sum_kick,← sum_kick,pullBack]
  simp only [channel_eq,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trace_back (a info coin : Bool) (p q : Pair) :
    pullBack a info coin p q diagOne = diagOne p q := by
  have inj : ∀ (x : Bool) (u v : Pair), jump x u = jump x v → u = v := by decide +kernel
  rw [average_back,activeTerm]
  by_cases e : p = q
  · subst q
    simp [diagOne,kick_norm]
  have k : exitLab info coin p ≠ exitLab info coin q :=
    fun t => e (inj info p q (congrArg Prod.fst t))
  simp [diagOne,k,e]

theorem compare_active (a c info coin : Bool) (p q : Pair) :
    activeTerm a info coin p q (testAgain c) =
      if info && (a ^^ c) then -probe c p q else probe c p q := by
  have k : ∀ (m : Bool) (x y : Pair),
      (active (jump m y) = true ∧ jump m x = flip (jump m y)) ↔
      (active y = true ∧ x = flip y) := by decide +kernel
  have f (x y : Pair) : x.1 ≠ x.2 ∧ y = flip x ↔ active x = true ∧ y = flip x := by
    rcases x with ⟨x,z⟩
    cases x <;> cases z <;> simp [active]
  by_cases g : active q = true ∧ p = flip q
  · obtain ⟨b,rfl⟩ := g
    rcases q with ⟨x,y⟩
    cases x <;> cases y <;> simp [active] at b
    all_goals cases info <;> cases a <;> cases c <;>
      norm_num [activeTerm,kickPhase,testAgain,exitLab,probe,jump,flip,active,turn,compareEntry]
  have r : compareEntry q p = 0 := if_neg (mt (f _ _).mp g)
  have h : compareEntry (jump info q) (jump info p) = 0 :=
    if_neg (mt (fun z => (k info p q).mp ((f _ _).mp z)) g)
  simp [activeTerm,exitLab,testAgain,probe,r,h]

theorem second_read (a c info coin : Bool) (p q : Pair) :
    pullBack a info coin p q (testAgain c) =
      if info && (a ^^ c) then 0 else probe c p q := by
  rw [average_back,compare_active]
  have h : testAgain c (p,false) (q,false) = probe c p q := by simp [testAgain]
  rw [h]
  split <;> ring

end ClockNetwork.Intervene.PairTest
