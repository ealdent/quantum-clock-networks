import GowdyGeometryVacuum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The ordinary C² hypothesis on the positive-time domain suffices

The mixed-partial identity follows from symmetry of the second Fréchet
derivative. Derivatives across t = 0 are never assumed.
-/

noncomputable section
namespace ADM.Gowdy
open Filter Set
open scoped Topology
set_option maxHeartbeats 700000

def halfPlane : Set (ℝ × ℝ) := {p | 0 < p.1}
def Smooth2 (f : Field) : Prop := ContDiffOn ℝ 2 f halfPlane

theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const continuous_fst

variable {f : Field} (hf : Smooth2 f) (p : ℝ × ℝ) (hp : 0 < p.1)
include hf hp

theorem Smooth2.at_point : ContDiffAt ℝ 2 f p :=
  ContDiffOn.contDiffAt hf (halfPlane_open.mem_nhds hp)

private theorem first_t :
    HasDerivAt (fun s => f (s,p.2)) (fderiv ℝ f p (1,0)) p.1 :=
  ((hf.at_point p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))

private theorem first_x :
    HasDerivAt (fun y => f (p.1,y)) (fderiv ℝ f p (0,1)) p.2 :=
  ((hf.at_point p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

private theorem second_t (g : Field) (v : ℝ × ℝ)
    (hg : ∀ q : ℝ × ℝ, 0 < q.1 → g q = fderiv ℝ f q v) :
    HasDerivAt (fun s => g (s,p.2)) (fderiv ℝ (fderiv ℝ f) p (1,0) v) p.1 := by
  have h := ((hf.at_point p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have e := (h.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).clm_apply (hasDerivAt_const p.1 v)
  rw [map_zero, add_zero] at e
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hp] with s hs
  exact hg (s,p.2) hs

private theorem second_x (g : Field) (v : ℝ × ℝ)
    (hg : ∀ q : ℝ × ℝ, 0 < q.1 → g q = fderiv ℝ f q v) :
    HasDerivAt (fun y => g (p.1,y)) (fderiv ℝ (fderiv ℝ f) p (0,1) v) p.2 := by
  have h := ((hf.at_point p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have e := (h.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).clm_apply (hasDerivAt_const p.2 v)
  rw [map_zero, add_zero] at e
  exact e.congr_of_eventuallyEq (Eventually.of_forall fun y => hg (p.1,y) hp)

omit hp in
theorem Smooth2.regular : Regular f := by
  have ht (q : ℝ × ℝ) (hq : 0 < q.1) : dt f q = fderiv ℝ f q (1,0) :=
    (first_t hf q hq).deriv
  have hx (q : ℝ × ℝ) (hq : 0 < q.1) : dx f q = fderiv ℝ f q (0,1) :=
    (first_x hf q hq).deriv
  refine ⟨fun q h => (first_t hf q h).differentiableAt.hasDerivAt,
    fun q h => (first_x hf q h).differentiableAt.hasDerivAt,
    fun q h => (second_t hf q h _ _ ht).differentiableAt.hasDerivAt,
    fun q h => (second_t hf q h _ _ hx).differentiableAt.hasDerivAt,
    fun q h => (second_x hf q h _ _ ht).differentiableAt.hasDerivAt,
    fun q h => (second_x hf q h _ _ hx).differentiableAt.hasDerivAt, ?_⟩
  intro q hq
  exact (second_t hf q hq _ _ hx).deriv.trans
    (((hf.at_point q hq).isSymmSndFDerivAt (by simp) (1,0) (0,1)).trans
      (second_x hf q hq _ _ ht).deriv.symm)

omit hf hp in
theorem vacuum_iff_C2 {φ γ : Field} (hφ : Smooth2 φ) (hγ : Smooth2 γ) :
    Vacuum φ γ ↔ Reduced φ γ := vacuum_iff hφ.regular hγ.regular

#print axioms Smooth2.at_point
#print axioms Smooth2.regular
#print axioms vacuum_iff_C2

end ADM.Gowdy
