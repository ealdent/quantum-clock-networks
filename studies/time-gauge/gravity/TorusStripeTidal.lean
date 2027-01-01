import TorusStripeExpansion
import TorusStripeIntrinsic

/-! # Electric Weyl curvature in the normal frame -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf)
open Helix (constField eval_constField)

/-- Electric part of Weyl, with its first spatial index raised.
Its identification with the actual spacetime curvature is proved in TorusStripeWeyl. -/
def electric (H : ℝ) (f : Leaf) : Tensor R :=
  act f.m.b (ricci chart f.m.G) + f.S • f.A - act f.A f.A -
    constField (2*H^2) • (delta : Tensor R)

/-- The electric contraction Eⁱⱼ Eʲᵢ, relative to the normal observer. -/
def tidal (H : ℝ) (f : Leaf) := diag (act (electric H f) (electric H f))

variable (hd : Ball s u.t (data s H p)) (hp : SmallWave p) (b : Gauge u)
include hd hp

theorem electric_launch :
    electric H (leaf b (data s H p)) = H^2 • block (wave p ^ 2)
      (wave p - (1/2:ℝ) • wave p^2 + (1/2:ℝ) • wave p^3)
      (-wave p - (1/2:ℝ) • wave p^2 - (1/2:ℝ) • wave p^3) := by
  let f := leaf b (data s H p)
  have hm : act f.m.b (ricci chart f.m.G) = 0 := flat_ricci hd
  change electric H f = _
  rw [electric,hm,zero_add,Leaf.S,show f.A = expansion H p from mixed hd hp b,
    expansion,block_delta]
  simp only [block_scale,block_weight,block_sub,block_act,block_diag]
  congr 1 <;> apply eval_ext <;> intro x <;>
    simp only [map_smul,map_mul,map_pow,map_sub,map_add,map_neg,map_one,
      smul_eq_mul,eval_constField] <;> ring

theorem tidal_value (x : Point) :
    eval x (tidal H (leaf b (data s H p))) =
      H^4 * (2*eval x (wave p)^2 + (7/2)*eval x (wave p)^4 + (1/2)*eval x (wave p)^6) := by
  rw [tidal,electric_launch hd hp b,block_scale,block_act,block_diag]
  simp only [map_smul,map_mul,map_pow,map_sub,map_add,map_neg,smul_eq_mul]
  ring

theorem tidal_gap (hne : p ≠ 0) :
    eval node (tidal H (leaf b (data s H p))) = 0 ∧
    0 < eval 0 (tidal H (leaf b (data s H p))) := by
  rw [tidal_value hd hp b,tidal_value hd hp b,wave_zero,wave_node]
  have hH := branch u
  constructor
  · ring
  · positivity

#print axioms electric_launch
#print axioms tidal_gap

end ADM.Quantum.TorusAtlas.Stripe
