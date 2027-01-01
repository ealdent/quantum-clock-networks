import GowdyVolumeRotorBase

/-! # A cyclic array of two finite fields per site

The signed representatives are centered about zero. The cyclic
substitutions in field space and the shift of the spatial lattice
use separate moduli, m and N respectively.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3200

abbrev Config (N m : ℕ) := ZMod N → ZMod m × ZMod m
abbrev Space (N m : ℕ) := Wave (Config N m)
abbrev SiteOp (N m : ℕ) [NeZero N] [NeZero m] := Operator (Config N m)

variable {N m : ℕ}

def readQ (δ : ℝ) (i : ZMod N) (c : Config N m) := δ * ((c i).1.valMinAbs : ℝ)
def readPsi (η : ℝ) (i : ZMod N) (c : Config N m) := η * ((c i).2.valMinAbs : ℝ)

def kick (i : ZMod N) (u : ZMod m × ZMod m) : Config N m := Pi.single i u

theorem kick_apply (i j : ZMod N) (u : ZMod m × ZMod m) :
    kick i u j = if j = i then u else 0 := Pi.single_apply i u j

def shiftAt (i : ZMod N) (u : ZMod m × ZMod m) : Equiv.Perm (Config N m) where
  toFun c := c + kick i u
  invFun c := c - kick i u
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

def rotate (a : ZMod N) : Equiv.Perm (Config N m) where
  toFun c i := c (i+a)
  invFun c i := c (i-a)
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

theorem rotate_apply (a : ZMod N) (c : Config N m) (j : ZMod N) :
    rotate a c j = c (j+a) := rfl

theorem rotate_add_kick (a i : ZMod N) (u : ZMod m × ZMod m) (c : Config N m) :
    rotate a (c + kick (i+a) u) = rotate a c + kick i u := by
  funext j
  simp only [rotate_apply,Pi.add_apply,kick_apply,add_left_inj]

theorem rotate_sub_kick (a i : ZMod N) (u : ZMod m × ZMod m) (c : Config N m) :
    rotate a (c - kick (i+a) u) = rotate a c - kick i u := by
  funext j
  simp only [rotate_apply,Pi.sub_apply,kick_apply,add_left_inj]

def factor (N : ℕ) (δ hbar : ℝ) := hbar / (2 * δ * spacing N)

variable [NeZero N] [NeZero m]

def turn (N m : ℕ) [NeZero N] [NeZero m] : Op (Space N m) := pull (rotate 1)

theorem turn_apply (x : Space N m) (c : Config N m) : turn N m x c = x (rotate 1 c) := rfl

theorem iterate_turn (x : Space N m) (c : Config N m) (k : ℕ) :
    (turn N m)^[k] x c = x (rotate (k : ZMod N) c) := by
  induction k generalizing c with
  | zero =>
    rw [Function.iterate_zero_apply,Nat.cast_zero]
    congr 1
    funext i
    simp only [rotate_apply,add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply',turn_apply,ih,Nat.cast_succ]
    congr 1
    funext i
    simp only [rotate_apply,add_assoc]

theorem turn_period (x : Space N m) : (turn N m)^[N] x = x := by
  ext c
  rw [iterate_turn,ZMod.natCast_self]
  congr 1
  funext i
  simp only [rotate_apply,add_zero]

def momentum (δ hbar : ℝ) (i : ZMod N) (u : ZMod m × ZMod m) : SiteOp N m :=
  center (shiftAt i u) (factor N δ hbar)

theorem momentum_apply (δ hbar : ℝ) (i : ZMod N) (u : ZMod m × ZMod m)
    (x : Space N m) (c : Config N m) :
    momentum δ hbar i u x c = -Complex.I * (factor N δ hbar : ℂ) *
      (x (c + kick i u) - x (c - kick i u)) := center_apply _ _ _ _

theorem momentum_covariant (δ hbar : ℝ) (i : ZMod N) (u : ZMod m × ZMod m)
    (x : Space N m) :
    turn N m (momentum δ hbar i u x) = momentum δ hbar (i+1) u (turn N m x) := by
  ext c
  simp only [turn_apply,momentum_apply]
  rw [rotate_add_kick 1 i u c,rotate_sub_kick 1 i u c]

theorem space_dim (N m : ℕ) [NeZero N] [NeZero m] : Module.finrank ℂ (Space N m) =
    (m*m)^N := by
  simp [Space,Wave,Config,finrank_euclideanSpace,ZMod.card]

#print axioms Config
#print axioms Space
#print axioms SiteOp
#print axioms readQ
#print axioms readPsi
#print axioms kick
#print axioms kick_apply
#print axioms shiftAt
#print axioms rotate
#print axioms rotate_apply
#print axioms rotate_add_kick
#print axioms rotate_sub_kick
#print axioms factor
#print axioms turn
#print axioms turn_apply
#print axioms iterate_turn
#print axioms turn_period
#print axioms momentum
#print axioms momentum_apply
#print axioms momentum_covariant
#print axioms space_dim
end ADM.Gowdy.VolumeRotor
