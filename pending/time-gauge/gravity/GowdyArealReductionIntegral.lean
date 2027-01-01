import GowdyArealReductionPath

/-! # The integrated ADM one-form with its global scale pair -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

namespace Path
variable {z : Path} {a ε : ℝ}

theorem Valid.cont (h : z.Valid a) :
    Continuous (z.F a) ∧ Continuous (z.G a) ∧ Continuous (z.U a) ∧ Continuous (z.W a) := by
  exact ⟨continuous_iff_continuousAt.mpr fun x => (h.hf.x (z.T a,x) h.hT).continuousAt,
    continuous_iff_continuousAt.mpr fun x => (h.hg.x (z.T a,x) h.hT).continuousAt,
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (h.hf.xt (z.T a,x) h.hT).continuousAt),
    continuous_iff_continuousAt.mpr fun x => (h.hf.xx (z.T a,x) h.hT).continuousAt⟩

theorem Valid.forms (h : z.Valid a) (ε : ℝ) :
    Continuous (z.conjugate ε a) ∧ Continuous (z.scaleDensity ε a) ∧
    Continuous (z.energyDensity ε a) ∧ Continuous (z.qVel a) ∧ Continuous (z.endpoint a) := by
  obtain ⟨hf,hg,hu,hw⟩ := h.cont
  have hv := h.cf
  have hb := h.cg
  have c₁ : Continuous (z.conjugate ε a) := by
    unfold conjugate P
    fun_prop
  refine ⟨c₁,?_,?_,?_,?_⟩
  · unfold scaleDensity; fun_prop
  · unfold energyDensity ArealCanonical.energy field Q; fun_prop
  · rw [show z.qVel a = _ from funext h.qVel_eq]
    fun_prop
  · rw [show z.endpoint a = _ from funext h.endpoint_eq]
    exact ((continuous_const.mul hg).add (continuous_const.mul hb)).add
      (((continuous_const.mul (hf.pow 2)).add
        (continuous_const.mul ((continuous_const.mul hf).mul hv))).div_const 4)

def scaleMomentum (z : Path) (ε a : ℝ) := ∫ x in 0..2*π, z.scaleDensity ε a x
def hamiltonian (z : Path) (ε a : ℝ) := ∫ x in 0..2*π, z.energyDensity ε a x
def waveForm (z : Path) (ε a : ℝ) := ∫ x in 0..2*π, z.conjugate ε a x * z.qVel a x
def admForm (z : Path) (ε a : ℝ) := ∫ x in 0..2*π, z.theta ε a x
def endForm (z : Path) (a : ℝ) := ∫ x in 0..2*π, z.endpoint a x

/-- Integration over the inhomogeneous circle, per unit coordinate area
of the two Killing directions. No spatially constant component is dropped. -/
theorem integrated (h : z.Valid a) (hε : ε^2 = 1) :
    z.admForm ε a + ε * z.endForm a =
      z.waveForm ε a + z.scaleMomentum ε a * deriv z.L a -
        ε * z.hamiltonian ε a * deriv z.R a := by
  obtain ⟨hp,hs,hH,hq,hb⟩ := h.forms ε
  have c₁ := hp.mul hq
  have c₂ := hs.mul (continuous_const (y:=deriv z.L a))
  have c₃ := ((continuous_const (y:=ε)).mul hH).mul (continuous_const (y:=deriv z.R a))
  have c₄ := (continuous_const (y:=ε)).mul hb
  have c₅ : Continuous (z.theta ε a) := by
    apply (((c₁.add c₂).sub c₃).sub c₄).congr
    intro x
    exact (eq_sub_of_add_eq (form h hε x)).symm
  unfold admForm waveForm endForm scaleMomentum hamiltonian
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
    (c₅.intervalIntegrable _ _) (c₄.intervalIntegrable _ _),
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add
    (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),← intervalIntegral.integral_sub
    ((c₁.add c₂).intervalIntegrable _ _) (c₃.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => form h hε x

end Path

#print axioms Path.Valid.cont
#print axioms Path.Valid.forms
#print axioms Path.integrated

end ADM.Gowdy.ArealReduction
