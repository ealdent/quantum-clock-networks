import GowdyCrossBase

/-! # Characteristic formulation of the unpolarized gravitational waves -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real

/-- First index true for the plus null component, second true for P. -/
abbrev Face := Bool × Bool
abbrev State := Face → ℝ
abbrev Bundle := Face → Field

def speed (s : Bool) : ℝ := if s then -1 else 1

def value (u : Bundle) (t x : ℝ) : State := fun i => u i (t,x)

/-- P=φ−log T. The entries are P_T ± P_x and exp(P)(ψ_T ± ψ_x). -/
def force (t : ℝ) (v : State) (i : Face) : ℝ :=
  -(v (true,i.2) + v (false,i.2))/(2*t) +
    if i.2 then v (i.1,false) * v (!i.1,false)
    else -v (i.1,true) * v (!i.1,false)

structure Solves (u : Bundle) (l r : ℝ) : Prop where
  cont : ∀ i, ContinuousOn (u i) (Set.Icc l r ×ˢ Set.univ)
  periodic : ∀ i t, t ∈ Set.Icc l r →
    Function.Periodic (fun x => u i (t,x)) (2*Real.pi)
  advect : ∀ i t x, t ∈ Set.Icc l r →
    HasDerivWithinAt (fun b => u i (b,x+speed i.1*(b-t)))
      (force t (value u t x) i) (Set.Icc l r) t

theorem abs_speed (s : Bool) : |speed s| = 1 := by cases s <;> simp [speed]

#print axioms force
#print axioms Solves
#print axioms abs_speed

end ADM.Gowdy.Cross.Char
