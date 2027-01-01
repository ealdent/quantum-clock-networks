import GowdyVolumeUVModeHamiltonian

/-! # Restriction to the zero-charge sector

Identifying this sector with one sequence retains all occupation
numbers, including zero, with no boundary parameter. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def diagonal (c : ℕ → ℂ) : Series := fun p => if p.1 = p.2 then c p.1 else 0

def Balanced (x : Series) : Prop := ∀ i j : ℕ, i ≠ j → x (i,j) = 0

theorem diagonal_apply (c : ℕ → ℂ) (i : ℕ) : diagonal c (i,i) = c i := if_pos rfl

theorem diagonal_injective : Function.Injective diagonal := by
  intro c d h
  funext i
  rw [← diagonal_apply c i,← diagonal_apply d i,h]

theorem diagonal_balanced (c : ℕ → ℂ) : Balanced (diagonal c) :=
  fun _ _ h => if_neg h

theorem balanced_iff_diagonal (x : Series) : Balanced x ↔ ∃ c, x = diagonal c := by
  refine ⟨fun hx => ⟨fun i => x (i,i),?_⟩,?_⟩
  · funext ⟨i,j⟩
    by_cases h : i = j
    · subst j
      rw [diagonal_apply]
    · rw [hx i j h,diagonal_balanced _ i j h]
  · rintro ⟨c,rfl⟩
    exact diagonal_balanced _

theorem charge_zero_iff (x : Series) : charge x = 0 ↔ Balanced x := by
  constructor
  · intro h i j hij
    have he : ((i:ℂ)-j)*x (i,j) = 0 := by rw [← charge_apply,h]; rfl
    exact (mul_eq_zero.mp he).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hij))
  · intro h
    funext ⟨i,j⟩
    rw [charge_apply]
    by_cases he : i = j
    · subst j
      rw [sub_self,zero_mul]
      rfl
    · rw [h i j he,mul_zero]
      rfl

theorem charge_diagonal (c : ℕ → ℂ) : charge (diagonal c) = 0 :=
  (charge_zero_iff _).mpr (diagonal_balanced c)

theorem H_balanced (k : ℝ) (n : ℕ) (b : ℝ) {x : Series} (hx : Balanced x) :
    Balanced (H k n b x) := by
  rw [← charge_zero_iff,← Module.End.mul_apply,← H_charge,Module.End.mul_apply,
    (charge_zero_iff _).mpr hx,map_zero]

theorem generator_off (k : ℝ) (n : ℕ) (b : ℝ) {x : Series} (hx : Balanced x)
    {i j : ℕ} (hij : i ≠ j) : ((-I) • H k n b) x (i,j) = 0 := by
  rw [LinearMap.smul_apply,Pi.smul_apply,H_balanced k n b hx i j hij,smul_zero]

theorem generator_row (k : ℝ) (n : ℕ) (b : ℝ) (c : ℕ → ℂ) (j : ℕ) :
    ((-I) • H k n b) (diagonal c) (j,j) =
      (j:ℂ)/2 * c (j-1) - ((j:ℂ)+1)/2 * c (j+1) -
        I * (j:ℂ) * (omega k n:ℂ) * (Real.exp b:ℂ) * c j := by
  rw [generator_apply,root_sq,root_sq,diagonal_apply,diagonal_apply,diagonal_apply,
    Nat.cast_add,Nat.cast_one]
  ring

/-- The exact tridiagonal equation, as a formal coefficient identity. -/
theorem generator_diagonal (k : ℝ) (n : ℕ) (b : ℝ) (c : ℕ → ℂ) :
    ((-I) • H k n b) (diagonal c) =
      diagonal (fun j => (j:ℂ)/2 * c (j-1) - ((j:ℂ)+1)/2 * c (j+1) -
        I * (j:ℂ) * (omega k n:ℂ) * (Real.exp b:ℂ) * c j) := by
  funext ⟨i,j⟩
  by_cases he : i = j
  · subst j
    rw [diagonal_apply,generator_row]
  · rw [generator_off k n b (diagonal_balanced _) he,diagonal_balanced _ i j he]

/-- Any componentwise Jacobi solution gives a solution for both real modes. -/
theorem diagonal_evolves (k : ℝ) (n : ℕ) (b : ℝ) {c : ℝ → ℕ → ℂ}
    (hc : ∀ j : ℕ, HasDerivAt (fun t => c t j)
      ((j:ℂ)/2 * c b (j-1) - ((j:ℂ)+1)/2 * c b (j+1) -
        I * (j:ℂ) * (omega k n:ℂ) * (Real.exp b:ℂ) * c b j) b)
    (p : ℕ × ℕ) :
    HasDerivAt (fun t => diagonal (c t) p) (((-I) • H k n b) (diagonal (c b)) p) b := by
  rw [generator_diagonal]
  rcases p with ⟨i,j⟩
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply]
    exact hc i
  · simp only [diagonal_balanced _ i j he]
    exact hasDerivAt_const b _

#print axioms diagonal
#print axioms Balanced
#print axioms diagonal_apply
#print axioms diagonal_injective
#print axioms diagonal_balanced
#print axioms balanced_iff_diagonal
#print axioms charge_zero_iff
#print axioms charge_diagonal
#print axioms H_balanced
#print axioms generator_off
#print axioms generator_row
#print axioms generator_diagonal
#print axioms diagonal_evolves

end ADM.Gowdy.VolumeUV.Mode
