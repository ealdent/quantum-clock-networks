import TorusGravitonOpAlgebra

/-! # Coordinate multipliers on a pair of traveling labels -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (analyze law)
open Fluct (slotStep slotStep_sq seat_raise E_raise E_raise_norm rise)
variable {i : Site} {r : AllOcc}

theorem block_raise_left (i : Site) (a b m : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, conj (z (left i)) * analyze AllMode (block i a b m x) z =
      (slotStep a:ℂ) * analyze AllMode (block i (a+1) b m x) z :=
  E_raise (left i) a m (Fluct.E (right i) b m x)

theorem block_raise_right (i : Site) (a b m : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, conj (z (right i)) * analyze AllMode (block i a b m x) z =
      (slotStep b:ℂ) * analyze AllMode (block i a (b+1) m x) z := by
  rw [block_flip,block_flip i a (b+1)]
  exact E_raise (right i) b m (Fluct.E (left i) a m x)

theorem E_raise_left_norm (i : Site) (n m d : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, ‖z (left i)‖^d * ‖analyze AllMode (E i n m x) z‖ =
      rise n d * ‖analyze AllMode (block i (n+d) n m x) z‖ :=
  E_raise_norm (left i) n m d (Fluct.E (right i) n m x)

theorem E_raise_right_norm (i : Site) (n m d : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, ‖z (right i)‖^d * ‖analyze AllMode (E i n m x) z‖ =
      rise n d * ‖analyze AllMode (block i n (n+d) m x) z‖ := by
  rw [show E i n m = block i n n m from rfl,block_flip,block_flip i n (n+d)]
  exact E_raise_norm (right i) n m d (Fluct.E (left i) n m x)

/-- Two distinct creation factors each contribute √(n+1). -/
theorem E_raise_pair (i : Site) (n m : ℕ) (x : Space) :
    ∀ᵐ z ∂law AllMode, conj (z (left i) * z (right i)) * analyze AllMode (E i n m x) z =
      ((n:ℂ)+1) * analyze AllMode (E i (n+1) m x) z := by
  change ∀ᵐ z ∂law AllMode, conj (z (left i) * z (right i)) *
    analyze AllMode (block i n n m x) z = ((n:ℂ)+1) * analyze AllMode (block i (n+1) (n+1) m x) z
  filter_upwards [block_raise_right i n n m x,block_raise_left i n (n+1) m x] with z hr hl
  rw [map_mul,mul_assoc,hr,mul_left_comm,hl,← mul_assoc,← Complex.ofReal_mul,slotStep_sq]
  push_cast
  rfl

abbrev testVector (i : Site) (a b : ℕ) (r : AllOcc) : Space :=
  basis AllMode (seated (left i) (right i) a b r)

theorem test_raise_left (hl : left i ∉ r) (a b : ℕ) :
    ∀ᵐ z ∂law AllMode, conj (z (left i)) * analyze AllMode (testVector i a b r) z =
      (slotStep a:ℂ) * analyze AllMode (testVector i (a+1) b r) z :=
  seat_raise _ a (restWith (distinct i) hl b)

theorem test_raise_right (hr : right i ∉ r) (a b : ℕ) :
    ∀ᵐ z ∂law AllMode, conj (z (right i)) * analyze AllMode (testVector i a b r) z =
      (slotStep b:ℂ) * analyze AllMode (testVector i a (b+1) r) z := by
  unfold testVector
  rw [seated_swap,seated_swap (left i) (right i) a (b+1)]
  exact seat_raise _ b (restWith (distinct i).symm hr a)

theorem test_raise_pair (hl : left i ∉ r) (hr : right i ∉ r) (a b : ℕ) :
    ∀ᵐ z ∂law AllMode, conj (z (left i) * z (right i)) * analyze AllMode (testVector i a b r) z =
      ((slotStep a:ℂ) * slotStep b) * analyze AllMode (testVector i (a+1) (b+1) r) z := by
  filter_upwards [test_raise_right hr a b,test_raise_left hl a (b+1)] with z hv hu
  rw [map_mul,mul_assoc,hv,mul_left_comm,hu]
  ring

#print axioms block_raise_left
#print axioms block_raise_right
#print axioms E_raise_left_norm
#print axioms E_raise_right_norm
#print axioms E_raise_pair
#print axioms test_raise_left
#print axioms test_raise_right
#print axioms test_raise_pair

end ADM.Quantum.Osgood.Pair
