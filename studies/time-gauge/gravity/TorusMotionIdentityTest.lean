import TorusMotionIdentity

/-! # One smooth test for the three momentum-dependent perturbations

Use the same midpoint momentum in both metric coefficients. This form needs
one estimate on the pairing against the momentum wave, even when its full
L² norm is larger than the square root of the excess energy. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 560000

open TorusAtlas.Complementary (mid)
open TorusMetric (bend)
open LatticeLift (kin_add_left kin_scale_left pair_rate)

def bendDiff (z z₀ : Q) (A : Tensor R) := bend z A - bend z₀ A

theorem pair_bendDiff (z z₀ : Q) (A B : Tensor R) :
    pair B (bendDiff z z₀ A) = 2 * diffK z z₀ A B := by
  rw [bendDiff,pair_sub,kappa_bend,kappa_bend,diffK,mul_sub]

theorem pair_bend_mid (z : Q) (P B : Tensor R) :
    pair B (bend z (mid (P+B) P)) = kappa z B B + 2 * kappa z P B := by
  rw [kappa_bend,mid,kappa,kin_scale_left,kin_add_left,kin_add_left,kappa,kappa]
  apply eval_ext
  intro x
  simp only [map_mul,map_smul,map_add,map_ofNat,smul_eq_mul]
  ring

theorem pair_bendDiff_mid (z z₀ : Q) (P B : Tensor R) :
    pair B (bendDiff z z₀ (mid (P+B) P)) =
      diffK z z₀ B B + 2 * diffK z z₀ P B := by
  rw [bendDiff,pair_sub,pair_bend_mid,pair_bend_mid,diffK,diffK]
  ring

/-- The first two terms see the metric difference. The final test is the
metric wave times a constant fixed by the homogeneous shear momentum. -/
def waveTest (u : Atlas s c) (d : TorusAtlas.State) : Tensor R :=
  bendDiff (u.core d) (u.core (low d)) (mid (u.P d) (u.P (low d))) -
    (2/3 * avg (kappa (u.core (low d)) (u.P (low d)) delta)) • waveQ d

theorem waveTest_pair (u : Atlas s c) (d : TorusAtlas.State) :
    let z := u.core d
    let z₀ := u.core (low d)
    let P := u.P (low d)
    let B := waveP u d
    avg (pair (waveTest u d) B) =
      avg (diffK z z₀ B B) + 2 * avg (diffK z z₀ P B) -
        2/3 * avg (kappa z₀ P delta) * avg (pair (waveQ d) B) := by
  dsimp only
  rw [pair_comm,waveTest,pair_sub,pair_rate,split_momentum u d,pair_bendDiff_mid,
    pair_comm (waveP u d) (waveQ d),map_sub,map_add,two_mul (diffK _ _ _ _),
    map_add,map_smul,smul_eq_mul,two_mul (avg (diffK _ _ _ _))]

theorem excess_test (hd : Ball s u.t d) :
    let z := u.core d
    let z₀ := u.core (low d)
    let P := u.P (low d)
    let X := waveQ d
    let B := waveP u d
    excess u d = exp d.1 * theta u d *
      (avg (kappa z₀ B B) - TorusStaticCurv.coeff z X +
       avg (pair (waveTest u d) B) + avg (restK z z₀ X P)) := by
  dsimp only
  rw [excess_factored hd,waveTest_pair]
  ring

#print axioms pair_bendDiff
#print axioms pair_bend_mid
#print axioms pair_bendDiff_mid
#print axioms waveTest_pair
#print axioms excess_test
end ADM.Quantum.Motion
