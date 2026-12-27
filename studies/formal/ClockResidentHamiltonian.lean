import Formal.ClockResidentOrder
import Formal.ClockResidentEnergy

/-! The computational basis consists of flag, two lamps, two data
bits and one mark per site. The second lamp makes it possible to test a
rival wiring in the very same space. Work first with the error of the
mark as the last coordinate. Physical bits will be restored by a
permutation of the basis. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset

variable {n : ℕ}

abbrev Lamps (n : ℕ) := Mask n × Mask n
abbrev Data (n : ℕ) := Lamps n × Mask n × Mask n
abbrev Point (n : ℕ) := Mask n × Data n × Mask n
abbrev Term (n : ℕ) := Fin n × Option (Bool × Bool)

def world (u : Data n) : World (Fin n) := ⟨u.1.1,u.2.1,u.2.2⟩

def plain (a : Mask n) (u : Data n) : Mask n := (see a (world u)).mark

def change (i : Fin n) : Bool × Bool → Data n → Data n
  | (false,false), ((x,y),l,r) => ((StillGround.flip i x,y),l,r)
  | (false,true), ((x,y),l,r) => ((x,StillGround.flip i y),l,r)
  | (true,false), ((x,y),l,r) => ((x,y),StillGround.flip i l,r)
  | (true,true), ((x,y),l,r) => ((x,y),l,StillGround.flip i r)

def step (p : Term n) (z : Point n) : Point n :=
  match p.2 with
  | none => (link p.1 z.1,z.2)
  | some t => (z.1,change p.1 t z.2.1,z.2.2)

theorem involutive (h : 2 ≤ n) (p : Term n) : Function.Involutive (step p) := by
  obtain ⟨i,_ | ⟨b,c⟩⟩ := p
  · intro z
    simp [step, reverse h]
  · rintro ⟨a,⟨⟨x,y⟩,l,r⟩,m⟩
    cases b <;> cases c <;> simp [step, change]

def zeroes (n : ℕ) : Mask n := fun _ => false

/-- Subtract a constant one from the bond count. It is always at least one. -/
def penalty (z : Point n) : ℕ :=
  (faults z.1).card - 1 + (univ.filter fun i => z.2.2 i).card

def bare (h : 2 ≤ n) : Law (Point n) (Term n) := ⟨penalty,step,involutive h⟩

theorem minimum [NeZero n] (z : Point n) :
    penalty z = 0 ↔ Good z.1 ∧ z.2.2 = zeroes n := by
  have aux : (univ.filter fun i => z.2.2 i).card = 0 ↔ z.2.2 = zeroes n := by
    rw [card_eq_zero, filter_eq_empty_iff]
    simp [funext_iff, zeroes]
  have := unavoidable z.1
  rw [penalty, Nat.add_eq_zero, aux, Good]
  exact and_congr_left' (by omega)

theorem preserved (h : 2 ≤ n) (p : Term n) (z : Point n) :
    penalty (step p z) = penalty z := by
  obtain ⟨i,_ | t⟩ := p <;> simp [penalty, step, preserves h]

theorem all_inputs (g : Data n → ℂ)
    (h : ∀ i t u, g (change i t u) = g u) (u v : Data n) : g u = g v := by
  rcases u with ⟨⟨x,y⟩,l,r⟩
  rcases v with ⟨⟨x',y'⟩,l',r'⟩
  have aux (f : Mask n → ℂ) (hf : ∀ i a, f (StillGround.flip i a) = f a)
      (a b : Mask n) := invariant_outside (fun _ => True) f (fun j _ => hf j) a b (by simp)
  exact (aux (fun s => g ((s,y),l,r)) (fun i s => h i (false,false) ((s,y),l,r)) x x').trans <|
    (aux (fun s => g ((x',s),l,r)) (fun i s => h i (false,true) ((x',s),l,r)) y y').trans <|
    (aux (fun s => g ((x',y'),s,r)) (fun i s => h i (true,false) ((x',y'),s,r)) l l').trans <|
    aux (fun s => g ((x',y'),l',s)) (fun i s => h i (true,true) ((x',y'),l',s)) r r'

theorem all_minima [NeZero n] (h : 2 ≤ n) (f : Point n → ℂ)
    (hf : ∀ p z, f (step p z) = f z) (s t : Point n)
    (hs : penalty s = 0) (ht : penalty t = 0) : f s = f t := by
  rcases s with ⟨a,u,e⟩
  rcases t with ⟨b,v,d⟩
  obtain ⟨ha,rfl⟩ := (minimum (a,u,e)).mp hs
  obtain ⟨hb,rfl⟩ := (minimum (b,v,d)).mp ht
  have C (c : Mask n) (hc : Good c) := connected h (fun m => f (m,u,zeroes n))
    (fun i m => hf (i,none) (m,u,zeroes n)) c hc
  exact ((C a ha).trans (C b hb).symm).trans (all_inputs (fun w => f (b,w,zeroes n))
    (fun i t w => hf (i,some t) (b,w,zeroes n)) u v)

end ClockNetwork.Resident.Ring
