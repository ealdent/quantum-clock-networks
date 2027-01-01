import LapseFirstMajorant

/-! # Squaring the window preserves the contact region and the lapse matching -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {l m : R} (P : Patch l m)

theorem square_window :
    window (rotor P.b) P.i (speed (rotor P.b) P.i ^ 2 * P.e ^ 2) = P.w ^ 2 := by
  unfold Patch.w window
  ring

def squared : Patch l m where
  b := P.b
  i := P.i
  e := (speed (rotor P.b) P.i)^2 * P.e^2
  c := P.c
  x := P.x
  eq := by
    rw [square_window,pow_two,← mul_assoc,← mul_assoc m]
    exact congrArg (· * P.w) P.eq
  sign := by
    intro y h
    rw [square_window,map_pow] at h
    exact P.sign y (fun he => h (by rw [show eval y P.w = 0 from he]; norm_num))
  sees := by rw [square_window,map_pow]; exact pow_ne_zero _ P.sees
  varies := P.varies

theorem squared_w : (squared P).w = P.w^2 := square_window P

def cx (n : ℕ) := P.C n + P.C (n+1)
def sx (n : ℕ) := P.S n + P.S (n+1)
def row (x : Point) (n : ℕ) : R :=
  eval x (cx P n) • cx P n + eval x (sx P n) • sx P n

theorem row_at (x y : Point) (n : ℕ) :
    eval y (row P x n) = eval x P.w * eval y P.w * edge (rotor P.b) x y n := by
  simp only [row,cx,sx,Patch.C,Patch.S,map_smul,smul_eq_mul,map_add,map_mul,edge,uC,uS]
  ring

theorem row_sum (x y : Point) (N : ℕ) :
    eval y (pairSum (row (squared P) x) N) =
      eval x P.w ^ 2 * edge (rotor P.b) x y 0 *
        (eval y P.w ^ 2 * square (dot (rotor P.b) x y) (det (rotor P.b) x y) N) := by
  rw [map_pair]
  simp only [row_at,pair_mul,edge_kernel,squared_w,map_pow]
  simp only [squared]
  ring

#print axioms square_window
#print axioms squared_w
#print axioms row_at
#print axioms row_sum

end ADM.LapseShell.First
