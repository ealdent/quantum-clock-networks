import TorusAtlasPacket
import TorusAtlasBall

/-! # One simultaneous solution of the projected constraints
Solving on the larger internal space makes finite-dimensional derivative
convergence transparent once physical coordinates are substituted.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

theorem Joint.free {l : State →L[ℝ] Coord} {h : Mat State} (hh : Joint l h)
    (hl : ‖l‖ ≤ 1) (v : State) : Free (h v) := by
  obtain ⟨F,hF,rfl⟩ := hh
  exact (Free.of_trig (TorusModuli.uniform_probe _).tt).add
    (hF.free (spread_budget _ (channel_le hl)) v)

def rawQ (h : Mat State) (t : ℝ) := base h t
def rawD (s c t : ℝ) := amount (Real.exp (-s)) c height t
def rawP (k : Mat State) (s t : ℝ) := prepare (Real.exp (-s)) height k t

/-- The frequency set and Fourier envelope are fixed before the perturbation.
The radius and all joint Fourier records are independent of the input. -/
structure Atlas (s c : ℝ) where
  t : ℝ
  M : ℝ
  D : ℝ
  h : Mat State
  k : Mat State
  Y : Mat State
  branch : c ≠ 0
  radius : 0 < t
  hsum : Joint xIn h
  ksum : Joint pIn k
  bounds : Patch (rawQ h t) (rawD s c t) (rawP k s t) (t • h) M D
  regular : Regular (linked (rawQ h t) (rawD s c t) (rawP k s t)) Y (2*M)
  solves : system (rawQ h t) (rawD s c t) (rawP k s t) Y = 0

theorem atlas_exists (s : ℝ) {c : ℝ} (hc : c ≠ 0) : Nonempty (Atlas s c) := by
  obtain ⟨h,eh,hh⟩ := joint_exists _ xIn_le
  obtain ⟨k,ek,hk⟩ := joint_exists _ pIn_le
  obtain ⟨t,M,D,Y,ht,hw,hr,he⟩ := LatticeAtlas.solve_profile hh hk (Real.exp (-s)) c height
  exact ⟨⟨t,M,D,h,k,Y,hc,ht,eh,ek,hw,hr,he⟩⟩


theorem Ball.altitude (e : Ball s t d) :
    LatticeChart.redshift (Real.exp (-s)) height t (param s t d) = Real.exp (-d.1) :=
  e.old.height

theorem Ball.amount (e : Ball s t d) (c : ℝ) :
    rawD s c t (param s t d) = (2/c)*Real.exp (-d.1) := e.old.amount c

theorem Ball.momentum (e : Ball s t d) (k : Mat State) :
    rawP k s t (param s t d) = Real.exp (-(2*d.1)) • t • k (param s t d) := by
  rw [rawP,prepare,e.altitude,sq,← Real.exp_add,show -d.1 + -d.1 = -(2*d.1) by ring]

#print axioms atlas_exists
#print axioms Ball.momentum
end ADM.Quantum.TorusAtlas
