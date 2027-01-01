import TorusFluctUnitError

/-! # Reduced even-sector evolution in the full anti-Wick representation -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

def unitCost (k n m : ℕ) : ℝ := (1 + rise (2*n) k) + (1 + rise (2*m) k)

theorem unitCost_nonneg (k n m : ℕ) : 0 ≤ unitCost k n m :=
  add_nonneg (add_nonneg zero_le_one (rise_nonneg _ _))
    (add_nonneg zero_le_one (rise_nonneg _ _))

/-- Quantitative form with an explicit constant. This applies to arbitrary
vectors, including states entangled with infinitely many spectator modes. -/
theorem unit_commutator_bound {i : AllMode} {F C : Probe AllMode} {a : ℝ} {k : ℕ}
    (hc : ∀ z, 0 ≤ C.value z) (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (Function.update z i 0) - a * (2 * (z i).im^2)| ≤
      (1 + ‖z i‖^k) * C.value z)
    (n m : ℕ) (x : Fock AllMode) :
    ‖⟪x, (F.op * E i (2*n) (2*m) - E i (2*n) (2*m) * F.op) x⟫_ℂ -
      (a : ℂ) * ((2*(n:ℂ) - 2*(m:ℂ))*unitEntry i x n m -
        b n*unitEntry i x (n+1) m - d n*unitEntry i x (n-1) m +
        b m*unitEntry i x n (m+1) + d m*unitEntry i x n (m-1))‖ ≤
      unitCost k n m * expect C.op x := by
  rw [← shearImage_sub]
  exact slot_commutator hc hi hf (2*n) (2*m) x

theorem unit_commutator_pow (k n m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : AllMode) (F C : Probe AllMode) (a : ℝ),
      (∀ z, 0 ≤ C.value z) →
      (∀ z w, C.value (Function.update z i w) = C.value z) →
      (∀ z, |F.value z - F.value (Function.update z i 0) - a * (2 * (z i).im^2)| ≤
        (1 + ‖z i‖^k) * C.value z) →
      ∀ x : Fock AllMode,
        ‖⟪x, (F.op * E i (2*n) (2*m) - E i (2*n) (2*m) * F.op) x⟫_ℂ -
          (a : ℂ) * ((2*(n:ℂ) - 2*(m:ℂ))*unitEntry i x n m -
            b n*unitEntry i x (n+1) m - d n*unitEntry i x (n-1) m +
            b m*unitEntry i x n (m+1) + d m*unitEntry i x n (m-1))‖ ≤ D * expect C.op x := by
  refine ⟨unitCost k n m,unitCost_nonneg _ _ _,?_⟩
  intro i F C a hc hi hf x
  exact unit_commutator_bound hc hi hf n m x

/-- Quartic remainder, uniform in the slot, symbols, coefficient and input state. -/
theorem unit_commutator (n m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : AllMode) (F C : Probe AllMode) (a : ℝ),
      (∀ z, 0 ≤ C.value z) →
      (∀ z w, C.value (Function.update z i w) = C.value z) →
      (∀ z, |F.value z - F.value (Function.update z i 0) - a * (2 * (z i).im^2)| ≤
        (1 + ‖z i‖^4) * C.value z) →
      ∀ x : Fock AllMode,
        ‖⟪x, (F.op * E i (2*n) (2*m) - E i (2*n) (2*m) * F.op) x⟫_ℂ -
          (a : ℂ) * ((2*(n:ℂ) - 2*(m:ℂ))*unitEntry i x n m -
            b n*unitEntry i x (n+1) m - d n*unitEntry i x (n-1) m +
            b m*unitEntry i x n (m+1) + d m*unitEntry i x n (m-1))‖ ≤ D * expect C.op x :=
  unit_commutator_pow 4 n m

#print axioms unitCost_nonneg
#print axioms unit_commutator_bound
#print axioms unit_commutator_pow
#print axioms unit_commutator

end ADM.Quantum.Osgood.Fluct
