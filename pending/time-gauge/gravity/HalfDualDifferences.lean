import HalfDualJetBase
import Mathlib.Data.Finset.NoncommProd

/-!
# Independent smearing variables and finite differences

A grid records the shift tⁿ, the smearing x of one chosen atom
and the independently smeared remaining atoms. The difference
operators act on scalar functions with no topological assumptions.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual.Grid
open TorusSpace
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 760000

abbrev Profiles := ℕ → R
abbrev Table := ℕ → R → Profiles → ℂ
abbrev Op := Module.End ℂ Table

def up : Op where
  toFun F n := F (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def xmul (t : R) : Op where
  toFun F n x := F n (t*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bumpAt (t : R) (i : ℕ) (y : Profiles) (j : ℕ) := if j = i then t*y j else y j

def ymul (t : R) (i : ℕ) : Op where
  toFun F n x y := F n x (bumpAt t i y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def front (t : R) := up - xmul t
def side (t : R) (i : ℕ) := up - ymul t i
def gap (t : R) (i : ℕ) := xmul t - ymul t i

variable (t : R) (i j : ℕ)

theorem side_eq : side t i = front t + gap t i := by unfold side front gap; abel

theorem xmul_comp (s : R) : xmul t * xmul s = xmul (s*t) := by
  apply LinearMap.ext
  intro F
  funext n x y
  change F n (s*(t*x)) y = F n (s*t*x) y
  rw [mul_assoc]

theorem xmul_one : xmul 1 = 1 := by
  apply LinearMap.ext
  intro F
  funext n x y
  change F n (1*x) y = F n x y
  rw [one_mul]

theorem xmul_xmul (s : R) : Commute (xmul t) (xmul s) := by
  show xmul t * xmul s = xmul s * xmul t
  rw [xmul_comp,xmul_comp,mul_comm s t]

theorem ymul_ymul (s : R) : Commute (ymul t i) (ymul s j) := by
  show ymul t i * ymul s j = ymul s j * ymul t i
  apply LinearMap.ext
  intro F
  funext n x y
  change F n x (bumpAt s j (bumpAt t i y)) = F n x (bumpAt t i (bumpAt s j y))
  congr 1
  funext k
  unfold bumpAt
  split <;> split <;> ring

theorem front_xmul (s : R) : Commute (front t) (xmul s) :=
  Commute.sub_left (show Commute up (xmul s) from rfl) (xmul_xmul t s)

theorem side_xmul (s : R) : Commute (side t i) (xmul s) :=
  Commute.sub_left (show Commute up (xmul s) from rfl) (show Commute (ymul t i) (xmul s) from rfl)

theorem gap_xmul (s : R) : Commute (gap t i) (xmul s) :=
  Commute.sub_left (xmul_xmul t s) (show Commute (ymul t i) (xmul s) from rfl)

theorem gap_gap : Commute (gap t i) (gap t j) :=
  Commute.sub_right (gap_xmul t i t)
    (Commute.sub_left (show Commute (xmul t) (ymul t j) from rfl) (ymul_ymul t i j t))

theorem front_gap : Commute (front t) (gap t i) :=
  Commute.sub_right (front_xmul t t)
    (Commute.sub_left (show Commute up (ymul t i) from rfl)
      (show Commute (xmul t) (ymul t i) from rfl))

theorem side_gap : Commute (side t i) (gap t j) := by
  rw [side_eq]
  exact Commute.add_left (front_gap t j) (gap_gap t i j)

theorem front_side : Commute (front t) (side t i) := by
  rw [side_eq]
  exact Commute.add_right (Commute.refl _) (front_gap t i)

theorem side_side : Commute (side t i) (side t j) := by
  rw [side_eq t j]
  exact Commute.add_right (front_side t i).symm (side_gap t i j)

def mask (t : R) (S : Finset ℕ) : Op :=
  S.noncommProd (gap t) (fun i _ j _ _ => gap_gap t i j)
def eliminate (t : R) (S : Finset ℕ) : Op :=
  S.noncommProd (side t) (fun i _ j _ _ => side_side t i j)
variable (S : Finset ℕ)
theorem mask_insert (hi : i ∉ S) : mask t (insert i S) = gap t i * mask t S :=
  Finset.noncommProd_insert_of_notMem S i _ _ hi
theorem elim_insert (hi : i ∉ S) : eliminate t (insert i S) = side t i * eliminate t S :=
  Finset.noncommProd_insert_of_notMem S i _ _ hi
theorem mask_empty : mask t ∅ = 1 := rfl
theorem elim_empty : eliminate t ∅ = 1 := rfl
theorem front_mask : Commute (front t) (mask t S) :=
  Finset.noncommProd_commute S _ _ _ (fun j _ => front_gap t j)
theorem side_mask : Commute (side t i) (mask t S) :=
  Finset.noncommProd_commute S _ _ _ (fun j _ => side_gap t i j)
theorem gap_mask : Commute (gap t i) (mask t S) :=
  Finset.noncommProd_commute S _ _ _ (fun j _ => gap_gap t i j)
theorem mask_xmul (s : R) : Commute (mask t S) (xmul s) :=
  (Finset.noncommProd_commute S _ _ _ (fun j _ => (gap_xmul t j s).symm)).symm
theorem side_elim : Commute (side t i) (eliminate t S) :=
  Finset.noncommProd_commute S _ _ _ (fun j _ => side_side t i j)
theorem front_elim : Commute (front t) (eliminate t S) :=
  Finset.noncommProd_commute S _ _ _ (fun j _ => front_side t j)
theorem swap {P Q : Op} (h : Commute P Q) (F : Table) : P (Q F) = Q (P F) :=
  LinearMap.congr_fun h.eq F
theorem power_more {P : Op} {F : Table} {n m : ℕ} (h : n ≤ m)
    (e : (P^n) F = 0) : (P^m) F = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm,pow_add,Module.End.mul_apply,e,LinearMap.map_zero]
#print axioms gap_gap
#print axioms side_side
#print axioms mask_insert
#print axioms front_mask
#print axioms side_elim
end ADM.Quantum.Half.Dual.Grid
