import SliceHorizonPair

/-! # Exact area and endpoint normal form for any signed pulse sequence -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
inductive Word where
  | nil
  | a (r : ℝ) (w : Word)
  | b (r : ℝ) (w : Word)

namespace Word

def x : Word → ℝ
  | nil => 0
  | a r w => r + w.x
  | b _ w => w.x

def y : Word → ℝ
  | nil => 0
  | a _ w => w.y
  | b r w => r + w.y

def area : Word → ℝ
  | nil => 0
  | a r w => r*w.y + w.area
  | b _ w => w.area

def travelA : Word → ℝ
  | nil => 0
  | a r w => |r| + w.travelA
  | b _ w => w.travelA

def travelB : Word → ℝ
  | nil => 0
  | a _ w => w.travelB
  | b r w => |r| + w.travelB

def length : Word → ℕ
  | nil => 0
  | a _ w | b _ w => w.length + 1

def Bounded : Word → Prop
  | nil => True
  | a r w | b r w => |r| ≤ 1 ∧ w.Bounded

def lo : Word → ℝ
  | nil => 0
  | a _ w => w.lo
  | b r w => min w.lo (r+w.y)

def hi : Word → ℝ
  | nil => 0
  | a _ w => w.hi
  | b r w => max w.hi (r+w.y)

def play {θ : ℝ} (P : Pairing θ) : Word → Op
  | nil => 1
  | a r w => P.A r * play P w
  | b r w => P.B r * play P w

end Word

variable {θ : ℝ}

theorem Word.norm_play (P : Pairing θ) (w : Word) (v : Space) : ‖w.play P v‖ = ‖v‖ := by
  induction w with
  | nil => rfl
  | a r w ih => rw [play,ContinuousLinearMap.mul_apply,P.normA,ih]
  | b r w ih => rw [play,ContinuousLinearMap.mul_apply,P.normB,ih]

theorem op_left (U V : Op) (a : ℂ) : (a • U) * V = a • (U * V) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem op_right (U V : Op) (a : ℂ) : U * (a • V) = a • (U * V) := by
  apply ContinuousLinearMap.ext
  intro v
  exact map_smul U a (V v)

theorem Word.form (P : Pairing θ) (w : Word) :
    w.play P = circle (w.area * θ) • (P.B w.y * P.A w.x) := by
  induction w with
  | nil => rw [play,x,y,area,zero_mul,circle_zero,P.a0,P.b0,one_mul,one_smul]
  | a r w ih =>
    rw [play,x,y,area,ih,op_right,← mul_assoc,P.exchange,op_left,mul_assoc (P.B w.y),
      ← P.addA,smul_smul,add_mul,circle_add,mul_comm (circle (w.area * θ))]
  | b r w ih => rw [play,x,y,area,ih,op_right,← mul_assoc,← P.addB]
#print axioms Word.norm_play
#print axioms op_left
#print axioms op_right
#print axioms Word.form

end ADM.Slice.GraphFlux.ProperNormal.Horizon
