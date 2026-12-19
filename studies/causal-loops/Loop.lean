import Init
/-!
An explicit instance of the known three-bit Araújo–Feix/Baumeler–Wolf
process. Checks the fixed point for every deterministic binary operation,
including cross-wiring two copies using the other copy's input. Functions
on Bool are represented without loss by their two-entry truth tables.
-/
namespace BitLoop

abbrev Triple := Bool × Bool × Bool
abbrev Gate := Bool × Bool
def gate (g : Gate) (x : Bool) : Bool := if x then g.2 else g.1
theorem allGates (f : Bool → Bool) : ∀ x, gate (f false, f true) x = f x := by
  intro x; cases x <;> rfl

def env (a b c : Bool) : Triple := ((!b && c), (!c && a), (!a && b))
def step (ga gb gc : Gate) (x : Triple) : Triple :=
  env (gate ga x.1) (gate gb x.2.1) (gate gc x.2.2)
def xs : List Triple :=
  [ (false,false,false), (true,false,false), (false,true,false), (true,true,false),
    (false,false,true), (true,false,true), (false,true,true), (true,true,true) ]
theorem allInputs (x : Triple) : x ∈ xs := by
  rcases x with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide
theorem distinct : xs.Nodup := by decide
def sols (ga gb gc : Gate) := xs.filter fun x => decide (step ga gb gc x = x)
theorem membership (a b c : Gate) (x : Triple) :
    x ∈ sols a b c ↔ step a b c x = x := by simp [sols, allInputs]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem single (a b c : Gate) : (sols a b c).length = 1 := by
  rcases a with ⟨a,A⟩; rcases b with ⟨b,B⟩; rcases c with ⟨c,C⟩
  cases a <;> cases A <;> cases b <;> cases B <;> cases c <;> cases C <;> decide

/-- C outputs 0 in the first copy, 1 in the second. A uses its second
input in copy one. B uses its first input in copy two. -/
def cross (flip : Bool) (x y : Triple) : Triple × Triple :=
  (env (if flip then y.1 else !y.1) false false, env false x.2.1 true)

theorem routed (flip : Bool) (x y : Triple) :
    cross flip x y = (x,y) ↔
    x = (false,x.2.1,false) ∧ y = (!x.2.1,false,x.2.1) ∧ flip = false := by
  rcases x with ⟨a,b,c⟩; rcases y with ⟨u,v,w⟩
  simp [cross, env]; cases flip <;> cases a <;> cases b <;> cases c <;>
    cases u <;> cases v <;> cases w <;> decide

theorem contradiction (x y : Triple) : cross true x y ≠ (x,y) := by
  rw [Ne, routed]; simp
theorem bootstrap (b : Bool) :
    cross false (false,b,false) (!b,false,b) = ((false,b,false),(!b,false,b)) :=
  (routed _ _ _).mpr ⟨rfl,rfl,rfl⟩
end BitLoop
