import TorusGravitonOpExpansion

/-! # The exact paired creation, annihilation and number terms -/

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

open Fluct (slotStep slotStep_sq)

private theorem diagonal (a b n : ℕ) (u : ℂ) :
    ((slotStep a:ℂ) * slotStep n) * (if a+1 = n+1 ∧ b = n then u else 0) +
      ((slotStep b:ℂ) * slotStep n) * (if a = n ∧ b+1 = n+1 then u else 0) =
    (2*(n:ℂ)+2) * (if a = n ∧ b = n then u else 0) := by
  by_cases h : a = n ∧ b = n
  · obtain ⟨rfl,rfl⟩ := h
    rw [← Complex.ofReal_mul,slotStep_sq]
    simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,if_true,and_self]
    ring
  simp [h]

private theorem lower (a b n : ℕ) (u : ℂ) :
    ((slotStep a:ℂ) * slotStep b) * (if a+1 = n ∧ b+1 = n then u else 0) =
      (n:ℂ) * (if a = n-1 ∧ b = n-1 then u else 0) := by
  cases n with
  | zero => simp
  | succ n =>
    by_cases h : a = n ∧ b = n
    · obtain ⟨rfl,rfl⟩ := h
      rw [← Complex.ofReal_mul,slotStep_sq]
      simp
    simp [h]

/-- Anti-Wick ordering gives two constant terms on the diagonal. The lowering
coefficient vanishes at the vacuum, where natural subtraction truncates. -/
theorem formImage_eq (i : Site) (k t : ℝ) (n m : ℕ) (y : Space) :
    formImage i k t n m y =
      (A k t:ℂ) • ((2*(n:ℂ)+2) • E i n m y) +
      (B k t:ℂ) • (((n:ℂ)+1) • E i (n+1) m y + (n:ℂ) • E i (n-1) m y) := by
  apply lp.ext
  funext μ
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [← basis_left,← basis_left]
  rw [formImage_test hl hr,inner_add_right,inner_smul_right,inner_smul_right,
    inner_smul_right,inner_add_right,inner_smul_right,inner_smul_right]
  simp only [testVector,basis_left,block_coord hl hr,E_coord hl hr]
  rw [diagonal,lower]

def unitEntry (i : Site) (x : Space) (n m : ℕ) : ℂ := ⟪x,E i n m x⟫_ℂ

theorem unitEntry_conj (i : Site) (x : Space) (n m : ℕ) :
    conj (unitEntry i x n m) = unitEntry i x m n := by
  rw [unitEntry,unitEntry,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,E_adjoint]

theorem unitEntry_bound (i : Site) {x : Space} (hx : ‖x‖ ≤ 1) (n m : ℕ) :
    ‖unitEntry i x n m‖ ≤ 1 := by
  have he := (E i n m).le_of_opNorm_le (E_norm _ _ _) x
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
    (he.trans (by simpa using hx)))

theorem formImage_entry (i : Site) (k t : ℝ) (n m : ℕ) (x : Space) :
    ⟪x,formImage i k t n m x⟫_ℂ =
      (A k t:ℂ) * ((2*(n:ℂ)+2) * unitEntry i x n m) +
      (B k t:ℂ) * (((n:ℂ)+1) * unitEntry i x (n+1) m + (n:ℂ) * unitEntry i x (n-1) m) := by
  rw [formImage_eq,inner_add_right,inner_smul_right,inner_smul_right,
    inner_smul_right,inner_add_right,inner_smul_right,inner_smul_right]
  rfl

/-- The two constant terms cancel in the commutator. -/
theorem formImage_rhs (i : Site) (k t : ℝ) (n m : ℕ) (x : Space) :
    Complex.I * (⟪x,formImage i k t n m x⟫_ℂ - conj ⟪x,formImage i k t m n x⟫_ℂ) =
      rhs k t (unitEntry i x) n m := by
  rw [formImage_entry,formImage_entry,rhs]
  simp only [map_add,map_mul,map_one,map_ofNat,map_natCast,Complex.conj_ofReal,unitEntry_conj]
  ring

#print axioms formImage_eq
#print axioms unitEntry_conj
#print axioms unitEntry_bound
#print axioms formImage_entry
#print axioms formImage_rhs

end ADM.Quantum.Osgood.Pair
