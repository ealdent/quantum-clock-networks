import OrderFamilyGap

/-! # Finite annihilating polynomials in one normal -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

def erase (U : End) (a : ℂ) : End := 1 - a • U

def cascade (U : End) : List ℂ → End
  | [] => 1
  | a :: xs => cascade U xs * erase U a

theorem erase_at (U : End) (a : ℂ) (p : E) : erase U a p = p - a • U p := rfl

theorem cascade_at (U : End) (a : ℂ) (xs : List ℂ) (p : E) :
    cascade U (a :: xs) p = cascade U xs (p - a • U p) := rfl

theorem commute_U (U : End) (xs : List ℂ) (p : E) :
    cascade U xs (U p) = U (cascade U xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rw [cascade_at,cascade_at,←ih,map_sub U,map_smul U]

theorem peel (U : End) (a : ℂ) (xs : List ℂ) (p : E) :
    cascade U (a :: xs) p = cascade U xs p - a • U (cascade U xs p) := by
  rw [cascade_at,map_sub,map_smul,commute_U]

theorem append (U : End) (xs ys : List ℂ) (p : E) :
    cascade U (xs ++ ys) p = cascade U ys (cascade U xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => rw [List.cons_append,cascade_at,cascade_at,ih]

theorem commute (U : End) (xs ys : List ℂ) (p : E) :
    cascade U ys (cascade U xs p) = cascade U xs (cascade U ys p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [peel,peel U a xs,map_sub,map_smul,commute_U,ih]

theorem Small.cascade (h : Small S n p) (xs : List ℂ) :
    Small S n (Family.cascade (act (B.op 1)) xs p) := by
  induction xs generalizing p with
  | nil => exact h
  | cons a xs ih =>
    rw [cascade_at]
    exact ih (h.sub ((h.normal 1).scale a))

#print axioms commute_U
#print axioms append
#print axioms commute
#print axioms Small.cascade
end Family
end Order

end ADM.Quantum.Response
