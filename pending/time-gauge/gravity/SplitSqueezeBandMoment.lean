import SplitSqueezeBandFourth
import SplitSqueezeBandControl
import SplitSqueezeCut
import SplitLocalPulse

/-! # The true bounded generator retains the first two vacuum columns -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace ComplexConjugate
open LocalPulse

def ground : Finite.Space := Finite.embed (1:Repeat.State)

theorem ground_unit : ‖ground‖ = 1 := by
  have h : ‖ground‖^2 = 1 := by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),ground,Finite.realizes.inner,Grid.gram_unit,
      MvPolynomial.coeff_zero_one,RCLike.one_re]
  nlinarith [norm_nonneg ground]

/-- The common compression at the scale of the fluctuation. -/
def A (j : ℕ) (d r : ℝ) : Slice.Pair.Op Finite.Space :=
  (((size (W.index j) d r)⁻¹ : ℝ):ℂ) • capped j d r

theorem self (j : ℕ) (d r : ℝ) : IsSelfAdjoint (A j d r) := by
  apply IsSelfAdjoint.smul _ (capped_self _ _ _)
  exact Complex.conj_ofReal _

theorem centered (hj : 10 ≤ j) (d r : ℝ) :
    ⟪ground,A j d r ground⟫_ℂ = 0 := by
  rw [A,ContinuousLinearMap.smul_apply,ground,capped_vacuum hj,inner_smul_right,
    inner_eq_zero_symm.mpr (state_vacuum _ _ _),mul_zero]

theorem twice (hj : 20 ≤ j) (d r : ℝ) :
    A j d r (A j d r ground) = Finite.embed (rescaled j d r (rescaled j d r 1)) := by
  rw [A,ground,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
    capped_twice hj,rescaled,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,map_smul,
    Complex.ofReal_inv]
  rfl

theorem r_sym (j : ℕ) (d r : ℝ) (u v : Repeat.State) :
    Grid.gram (rescaled j d r u) v = Grid.gram u (rescaled j d r v) := by
  change Grid.gram ((size (W.index j) d r:ℂ)⁻¹ • op _ d r u) v =
    Grid.gram u ((size (W.index j) d r:ℂ)⁻¹ • op _ d r v)
  rw [Grid.gram_smul_left,Grid.gram_smul_right,map_inv₀,Complex.conj_ofReal,symmetric]

theorem moment_identity (hj : 20 ≤ j) (d r : ℝ) :
    ‖A j d r (A j d r ground)‖^2 =
      ‖Grid.gram 1 ((rescaled j d r * rescaled j d r * rescaled j d r * rescaled j d r) 1)‖ := by
  rw [twice hj]
  simp only [Module.End.mul_apply]
  rw [← r_sym j d r 1,← r_sym j d r (rescaled _ _ _ 1),← Finite.realizes.inner,
    inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_of_nonneg (norm_nonneg _)]

#print axioms ground_unit
#print axioms self
#print axioms centered
#print axioms twice
#print axioms r_sym
#print axioms moment_identity

end ADM.Split.Squeeze.Band
