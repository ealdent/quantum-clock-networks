import SplitSemiWick
import SplitRepeatVacuum

/-! # Displaced Wick blocks evaluate exactly in the Fock vacuum -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ} {κ A : Type} [Ring A] [Algebra ℂ A]

/-- Assign the classical scalar to the creation side of the split. -/
def displacedSplit {G : Family (Addr n κ) A} (S : SplitWick.Split G)
    (z : Config n κ) (d : ℝ) : SplitWick.Split (Semi.displaced G z d) where
  up a := (z a : ℂ) • (1 : A) + (d : ℂ) • S.up a
  down a := (d : ℂ) • S.down a
  field a := by rw [Semi.displaced_φ, S.field, smul_add, add_assoc]
  cross a b := by
    simp only [Semi.displaced_C, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, S.cross]
    module
  commute a b := by
    simp only [smul_mul_assoc, mul_smul_comm, S.commute a b]

/-- The unshifted part of a normal-ordered insertion has zero expectation. -/
private theorem vac_insert (a : Addr n Slot) (X : Repeat.End) :
    let S := (Wave.Cube.frame (n+1)).split Slot
    vacuum (S.up a * X + X * S.down a) = 0 := by
  let F := Wave.Cube.frame (n+1)
  change vacuum (F.lift (Grid.raise F.s) a * X + X * F.lift (Grid.lower F.s) a) = 0
  have h : F.lift (Grid.raise F.s) a * X + X * F.lift (Grid.lower F.s) a =
      ∑ k ∈ F.modes, (F.E a.1 k : ℂ) • Wave.prepend F.s (k,a.2) X := by
    simp only [Wave.Frame.lift, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, Wave.prepend, smul_add, smul_mul_assoc, mul_smul_comm]
  rw [h, vact, Wave.gram_sum]
  simp only [Wave.prepend_vacuum, mul_zero, Finset.sum_const_zero]

theorem vac_displaced_word (z : Raw n) (d : ℝ) (l : List (Addr n Slot)) :
    vacuum ((Semi.displaced (Fock n) z d).W l) = (mono z l : ℂ) := by
  induction l with
  | nil =>
    rw [Family.W_nil, vact, Module.End.one_apply, Grid.gram_unit, MvPolynomial.coeff_zero_one]
    simp [mono]
  | cons a l ih =>
    let S : SplitWick.Split (Fock n) := (Wave.Cube.frame (n+1)).split Slot
    let X := (Semi.displaced (Fock n) z d).W l
    have h : vacuum (S.up a * X + X * S.down a) = 0 := vac_insert a X
    rw [(displacedSplit S z d).wick_head]
    change vacuum (((z a : ℂ) • (1 : Repeat.End) + (d : ℂ) • S.up a) * X +
      X * ((d : ℂ) • S.down a)) = _
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm,
      add_assoc, ← smul_add, map_add, map_smul, map_smul, h, smul_zero, add_zero,
      smul_eq_mul, mono_cons, Complex.ofReal_mul]
    exact congrArg ((z a : ℂ) * ·) ih

/-- Equality on all configurations, with no nonzero-scale hypothesis. -/
theorem vac_displaced (z : Raw n) (d : ℝ) (P : Chart n Slot) :
    Repeat.vacuum (P.wick (Semi.displaced (Repeat.Fock n) z d)) = ((P.eval z : ℝ) : ℂ) := by
  simp only [Block.wick, map_sum, map_smul, smul_eq_mul, vac_displaced_word,
    Block.eval, Complex.ofReal_sum, Complex.ofReal_mul]

#print axioms displacedSplit
#print axioms vac_displaced_word
#print axioms vac_displaced

end ADM.Split.FlatPair
