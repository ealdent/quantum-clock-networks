import GowdyArealReductionEvolution
import GowdyArealReverse
import GowdyHistory

/-! # Both time orientations implement the wave part of the canonical vacuum flow -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory
open Weyl (Time)
open Physical (fixed Sector)
open Real
open scoped InnerProductSpace

abbrev Sign := {ε : ℝ // ε^2 = 1}

variable (e : Sign)

theorem cases_sign : e.val = 1 ∨ e.val = -1 := sq_eq_one_iff.mp e.property

def tower (s t : Time) : Op Sector :=
  if e.val = 1 then Physical.evolution s t else ArealReverse.evolution s t

def waves (s t : Time) : Op fixed :=
  if e.val = 1 then Physical.evolve s t else ArealReverse.evolve s t

theorem waves_val (s t : Time) (x : fixed) : (waves e s t x).val = tower e s t x.val := by
  unfold waves tower
  split <;> rfl

theorem waves_self (s : Time) (x : fixed) : waves e s s x = x := by
  unfold waves
  split
  · exact Physical.evolve_self s x
  · exact ArealReverse.evolve_self s x

theorem waves_comp (s t u : Time) (x : fixed) :
    waves e t u (waves e s t x) = waves e s u x := by
  unfold waves
  split
  · exact Physical.evolve_comp s t u x
  · exact ArealReverse.evolve_comp s t u x

theorem waves_joint : Continuous (fun z : Time × Time × fixed => waves e z.1 z.2.1 z.2.2) := by
  by_cases h : e.val = 1
  · simpa only [waves,h,if_true] using Physical.evolve_joint
  simpa only [waves,h,if_false] using ArealReverse.evolve_joint

open ArealReduction (oriented oscillators)

theorem covariant (s t : Time) :
    Physical.Covariant (fun i => oriented e.val (Fock.transfer s t i)) (tower e s t) := by
  rcases cases_sign e with h|h
  · simpa only [tower,h,if_true,oriented,one_mul] using Physical.covariant s t
  · simpa only [tower,h,show ¬ (-1:ℝ) = 1 by norm_num,if_false,oriented,neg_one_mul,
      ArealReverse.rev] using ArealReverse.covariant s t

def time (l a : ℝ) := areaAt (a-l)

theorem time_val (l a : ℝ) : (time l a).val = exp a / exp l := exp_sub _ _

theorem implements (a b : ℝ) (x : ArealReduction.Phase) (i : ℕ) (v : Sector) :
    let l := x.val.ell
    let V := tower e (time l a) (time l b)
    let y := ArealReduction.flow e.property (exp_pos a) (exp_pos b) x
    V (Physical.Local i (oscillators x.val.data i) v) =
      Physical.Local i (oscillators y.val.data i) (V v) := by
  intro l V y
  have he := ArealReduction.flow_modes e.property (exp_pos a) (exp_pos b) x i
  have ht (u : ℝ) : time l u = ⟨exp u / exp l,div_pos (exp_pos u) (exp_pos l)⟩ :=
    Subtype.ext (time_val l u)
  have hc := covariant e (time l a) (time l b) i (oscillators x.val.data i) v
  rw [ht a,ht b] at hc
  unfold y V
  rw [he,ht a,ht b]
  exact hc

#print axioms cases_sign
#print axioms waves_val
#print axioms waves_self
#print axioms waves_comp
#print axioms waves_joint
#print axioms covariant
#print axioms time_val
#print axioms implements

end ADM.Gowdy.ArealHilbert
