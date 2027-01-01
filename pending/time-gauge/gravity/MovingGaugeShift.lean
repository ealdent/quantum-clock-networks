import MovingGaugeCharacter

/-! # The obstruction evaluated on a symmetric spatial deformation -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Slice Slice.GroupLaw Slice.Pair
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Op E} {T a : Op E} {x y : E} {τ : ℝ}

/-- A real matrix element on a *fixed* pair of vectors. -/
def test (T : Op E) (x y : E) : ℝ := 2 * (⟪T x,y⟫_ℂ).re

/-- A smooth spatial flow and its operator coefficient. Only the two
displayed vectors must have velocity. T preserves the velocity domain by
the finite covariance law. -/
structure Term (T : Op E) (x : E) where
  flow : ℝ → Op E
  group : GroupLaw flow
  rate : ℝ
  char : Character flow T rate
  coeff : Op E
  self : IsSelfAdjoint coeff
  comm : Commute coeff T
  base : E
  weighted : E
  dbase : HasDerivAt (fun t => flow t x) base 0
  dweighted : HasDerivAt (fun t => flow t (coeff x)) weighted 0

def Term.shift (d : Term T x) : E := (1/2:ℝ) • (d.coeff d.base + d.weighted)

theorem Term.identity (d : Term T x) (ht : IsSelfAdjoint T) :
    test T x d.shift = -d.rate * (⟪T (x - T x),d.coeff x⟫_ℂ).re := by
  have hd := (d.char.deriv d.group d.dbase).inner ℂ d.dweighted
  have he : (fun t => ⟪d.flow t (T x),d.flow t (d.coeff x)⟫_ℂ) =
      fun _ => ⟪T x,d.coeff x⟫_ℂ := funext fun _ => d.group.inner _ _ _
  rw [he,d.group.zero,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply] at hd
  have hh := congrArg Complex.re (hd.unique (hasDerivAt_const 0 _))
  have hca : d.coeff (T x) = T (d.coeff x) := congrArg (fun R : Op E => R x) d.comm.eq
  have hz : (⟪T x,d.coeff d.base⟫_ℂ).re = (⟪T d.base,d.coeff x⟫_ℂ).re := by
    have ht' : ⟪T d.base,d.coeff x⟫_ℂ = ⟪d.base,T (d.coeff x)⟫_ℂ := ht.isSymmetric _ _
    have ha : ⟪d.coeff (T x),d.base⟫_ℂ = ⟪T x,d.coeff d.base⟫_ℂ := d.self.isSymmetric _ _
    rw [← ha,hca,ht',← inner_conj_symm,Complex.conj_re]
  unfold test shift
  rw [← Complex.coe_smul,inner_smul_right,inner_add_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,hz]
  rw [inner_add_left,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
    Complex.add_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.zero_re] at hh
  linarith

def divergence {ι : Type} [Fintype ι] (d : ι → Term T x) : Op E :=
  ∑ i, (d i).rate • (d i).coeff

theorem spatial_test {ι : Type} [Fintype ι] (d : ι → Term T x) (ht : IsSelfAdjoint T) :
    test T x (∑ i, (d i).shift) =
      -(⟪T (x - T x),divergence d x⟫_ℂ).re := by
  have hsm : test T x (∑ i, (d i).shift) = ∑ i, test T x (d i).shift := by
    simp only [test,inner_sum,Complex.re_sum,Finset.mul_sum]
  rw [hsm]
  simp only [divergence,ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sum,Complex.re_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(d i).identity ht,← Complex.coe_smul,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

#print axioms Term.identity
#print axioms spatial_test
end ADM.MovingGauge
