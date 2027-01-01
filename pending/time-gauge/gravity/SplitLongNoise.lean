import SplitLongQuantum
import SplitFlatDegreeWick
import SplitForm
import SplitSqueezeEighth

/-! # The area rate bounds the product of two quantum constraint residuals -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

open AxialData
variable {k : ℤ} {a b : Cell n → ℝ} {p t : ℝ}

variable {d : ℝ}

def probe (z : Raw n) (d : ℝ) (e : E) := Semi.raw [.leaf e] d z

theorem leaf_symm (z : Raw n) (d : ℝ) (e : E) (x y : Repeat.State) :
    Grid.gram (probe z d e x) y = Grid.gram x (probe z d e y) := by
  rw [probe,NodalWick.raw_leaf,FlatPair.affine_wick]
  exact W.wick_sym _ _ _ _

def noise (z : Raw n) (d : ℝ) (e : E) := ‖Finite.embed (probe z d e 1)‖

theorem comm_bound (z : Raw n) (hd : d ≠ 0) (e f : E) :
    d^2 * ‖Grid.gram 1 (Semi.Test.D d (probe z d e) (probe z d f) 1)‖ ≤
    2 * noise z d e * noise z d f := by
  let A := probe z d e
  let B := probe z d f
  have hs : Grid.gram 1 (A (B 1) - B (A 1)) = Grid.gram (A 1) (B 1) - Grid.gram (B 1) (A 1) := by
    rw [sub_eq_add_neg,←neg_one_smul ℂ (B (A 1)),Grid.gram_add_right,Grid.gram_smul_right,
      neg_one_mul,←sub_eq_add_neg]
    rw [show Grid.gram (A 1) (B 1) = Grid.gram 1 (A (B 1)) from leaf_symm z d e _ _,
      show Grid.gram (B 1) (A 1) = Grid.gram 1 (B (A 1)) from leaf_symm z d f _ _]

  change d^2 * ‖Grid.gram 1 (Semi.Test.D d A B 1)‖ ≤ _
  rw [Semi.Test.D,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,
    Module.End.mul_apply,Grid.gram_smul_right,hs,norm_mul,norm_mul,norm_inv,norm_neg,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg d),
    mul_one,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hd),one_mul]
  apply (norm_sub_le _ _).trans
  rw [← Finite.realizes.inner, ← Finite.realizes.inner]
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  unfold noise
  dsimp [A,B]
  exact le_of_eq (by ring)

theorem noise_clock (hz : Flat z) (hd : d ≠ 0) (X : Vec R) (k : ℤ) (δ : ℝ) :
    d^2 * |clock z X| * |factor n k| ≤
      2 * noise z d (spatial (cosineShift k δ)) * noise z d (spatial (sineShift k δ)) := by
  have b := comm_bound z hd (spatial (cosineShift k δ)) (spatial (sineShift k δ))
  change d^2 * ‖divided z d k δ‖ ≤ _ at b
  rw [divided_clock hz hd X,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,←mul_assoc] at b
  exact b

#print axioms leaf_symm
#print axioms comm_bound
#print axioms noise_clock

end ADM.Split.AxialLie
