import TorusQuadraticDynamics
import TorusGravitonSampleBound

/-! # Bernstein weights on the physical wave algebra -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Bernstein
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {T P : End} {n : ℕ} {y : ℝ}

/-- The scalar nodes lie in [-1,1] at positive degree. -/
abbrev node (n : ℕ) (k : Fin (n+1)) := Sample.raw n k

/-- Scalar Bernoulli weight at signal y. -/
def weight (n : ℕ) (y : ℝ) (k : Fin (n+1)) : ℝ :=
  n.choose k.val • (((1+y)/2)^k.val * ((1-y)/2)^(n-k.val))

/-- Positive operator weight for a Hermitian contraction on the neutral space. -/
abbrev W (T : End) (n : ℕ) (k : Fin (n+1)) : End := Sample.measurement T n k

/-- Fixed operator obtained by weighting the target operations with the clock effects. -/
def blend (T : End) (n : ℕ) (P : Fin (n+1) → End) : End := ∑ k, W T n k * P k

theorem node_range (hn : 0 < n) (k : Fin (n+1)) : |node n k| ≤ 1 :=
  Sample.raw_range hn k

theorem W_sa (ha : IsSelfAdjoint T) (n : ℕ) (k : Fin (n+1)) :
    IsSelfAdjoint (W T n k) := Sample.effect_sa ha _ _

theorem W_pos (ha : IsSelfAdjoint T) (hc : ‖T‖ ≤ 1) (n : ℕ) (k : Fin (n+1)) :
    Sample.Positive (W T n k) := Sample.effect_pos ha hc _ _

theorem W_sum (T : End) (n : ℕ) : ∑ k, W T n k = 1 := Sample.total T n

private theorem commute_scale {B : End} (h : Commute P B) (z : ℂ) : Commute P (z • B) := by
  change P * (z • B) = (z • B) * P
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]
  exact congrArg (z • ·) (DFunLike.congr_fun h.eq x)

theorem W_commute (h : Commute P T) (n : ℕ) (k : Fin (n+1)) :
    Commute P (W T n k) := by
  have hy : Commute P (Sample.yes T) :=
    commute_scale ((Commute.one_right P).add_right h) _
  have hn : Commute P (Sample.no T) :=
    commute_scale ((Commute.one_right P).sub_right h) _
  exact ((hy.pow_right k.val).mul_right (hn.pow_right (n-k.val))).smul_right (n.choose k.val)

theorem weight_nonneg (hy : |y| ≤ 1) (n : ℕ) (k : Fin (n+1)) :
    0 ≤ weight n y k := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  exact nsmul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) _

#print axioms W_pos
#print axioms W_sum
#print axioms W_commute
#print axioms weight_nonneg

end ADM.Quantum.Osgood.Quadratic.Bernstein
