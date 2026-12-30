import RetardedRecover
import RetardedInvisible

/-! # Joint constraint images separate all smooth configurations

This concerns the kernel of the quotient map. It has no implication
that point evaluation descends to the quotient. In fact it cannot.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open GravStationary

variable (u : Interaction) (h : Stationary.Critical u)

def scalarTest (f : R) : Test u := Weight.insert (clock u f) (Weight.start _)

theorem scalarTest_val (f : R) : (scalarTest u f).val = atom (probe f) :=
  congrArg Subtype.val (Weight.insert_start (clock u f))

theorem follow_mem (p : Test u) : follow u 1 1 p ∈ constraints u h := by
  rw [constraints_eq,LinearMap.mem_ker,universal_zero_iff]
  intro w
  rw [physical_at,follow_zero,map_zero]

theorem agree_of_hidden {z t : Q}
    (e : ∀ p : Test u, p ∈ constraints u h → p.val.val z = p.val.val t) : z=t := by
  apply identify (u := u) (Λ := 0)
  · intro f
    have eq := e _ (follow_mem u h (scalarTest u f))
    rwa [follow_val,scalarTest_val] at eq
  · intro f
    have eq := e _ (follow_mem u h (follow u 1 1 (scalarTest u f)))
    rwa [follow_val,follow_val,scalarTest_val] at eq
  · intro a b f
    have m : liftedDifference u 1 1 1 a b f 1 ∈ constraints u h := by
      rw [constraints_eq,LinearMap.mem_ker,invisible]
    have eq := e _ m
    rwa [liftedDifference_val,← polarization u 0 (r:=1) (t:=1)] at eq

theorem constraint_separates {z t : Q} (hne : z ≠ t) :
    ∃ p : Test u, p ∈ constraints u h ∧ p.val.val z ≠ p.val.val t := by
  by_contra! e
  exact hne (agree_of_hidden u h e)

#print axioms follow_mem
#print axioms agree_of_hidden
#print axioms constraint_separates
end ADM.Quantum.Retarded
