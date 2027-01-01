import TorusFluctUnitQuadratic

/-! # Exact even-sector coefficients, including the vacuum boundary -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

private theorem diagonal_shift (k n : ℕ) (u : ℂ) :
    ((slotStep k:ℂ) * slotStep (2*n)) * (if k+1 = 2*n+1 then u else 0) =
      (2*(n:ℂ)+1) * (if k = 2*n then u else 0) := by
  by_cases h : k = 2*n
  · subst k
    rw [if_pos rfl,if_pos rfl,← Complex.ofReal_mul,slotStep_sq]
    push_cast
    rfl
  simp [h]

private theorem upward_shift (k n : ℕ) (u : ℂ) :
    (rise (2*n) 2:ℂ) / 2 * (if k = 2*n+2 then u else 0) =
      (b n:ℂ) * (if k = 2*(n+1) then u else 0) := by
  rw [rise_even,show 2*(n+1) = 2*n+2 by omega,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

private theorem downward_shift (k n : ℕ) (u : ℂ) :
    (rise k 2:ℂ) / 2 * (if k+2 = 2*n then u else 0) =
      (d n:ℂ) * (if k = 2*(n-1) then u else 0) := by
  cases n with
  | zero => simp [d]
  | succ n =>
    rw [Nat.succ_sub_one,show 2*(n+1) = 2*n+2 by omega]
    by_cases h : k = 2*n
    · subst k
      rw [if_pos rfl,if_pos rfl,rise_down,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    simp [h]

/-- The anti-Wick quadratic is N+1 minus half the two double shifts.
Only its composition with a matrix unit is used. -/
theorem shearImage_even (i : AllMode) (n m : ℕ) (y : Space) :
    shearImage i (2*n) m y =
      (2*(n:ℂ)+1) • E i (2*n) m y -
      (b n:ℂ) • E i (2*(n+1)) m y - (d n:ℂ) • E i (2*(n-1)) m y := by
  apply lp.ext
  funext μ
  obtain ⟨k,r,rfl⟩ := seats_cover i μ
  rw [← basis_left,← basis_left,shearImage_seat,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_smul_right]
  simp only [basis_left,E_coord]
  rw [diagonal_shift,upward_shift,downward_shift]

theorem shearImage_entry (i : AllMode) (n m : ℕ) (x : Space) :
    ⟪x,shearImage i (2*n) (2*m) x⟫_ℂ =
      (2*(n:ℂ)+1) * unitEntry i x n m -
      b n * unitEntry i x (n+1) m - d n * unitEntry i x (n-1) m := by
  rw [shearImage_even,inner_sub_right,inner_sub_right,
    inner_smul_right,inner_smul_right,inner_smul_right]
  rfl

theorem unitEntry_conj (i : AllMode) (x : Space) (n m : ℕ) :
    conj (unitEntry i x n m) = unitEntry i x m n := by
  rw [unitEntry,unitEntry,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,E_adjoint]

theorem shearImage_sub (i : AllMode) (n m : ℕ) (x : Space) :
    ⟪x,shearImage i (2*n) (2*m) x⟫_ℂ - conj ⟪x,shearImage i (2*m) (2*n) x⟫_ℂ =
      (2*(n:ℂ) - 2*(m:ℂ))*unitEntry i x n m -
        b n*unitEntry i x (n+1) m - d n*unitEntry i x (n-1) m +
        b m*unitEntry i x n (m+1) + d m*unitEntry i x n (m-1) := by
  rw [shearImage_entry,shearImage_entry]
  simp only [map_sub,map_add,map_mul,map_one,map_ofNat,map_natCast,Complex.conj_ofReal,
    unitEntry_conj]
  ring

#print axioms shearImage_even
#print axioms shearImage_entry
#print axioms unitEntry_conj
#print axioms shearImage_sub

end ADM.Quantum.Osgood.Fluct
