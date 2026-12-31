import TorusQuadraticMomentBase
import TorusUnitaryCoreUnique

/-! # The phase-correct oscillator evolution on the full ambient Fock space. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

theorem cap_dense (x : Space) (ε : ℝ) (he : 0 < ε) :
    ∃ n y, ParticleCap y n ∧ ‖x-y‖ < ε := by
  classical
  have ht : Tendsto (fun F => AntiWick.project F x) atTop (𝓝 x) := by
    simp only [AntiWick.project_apply]
    exact (AntiWick.basis AllMode).hasSum_repr x
  obtain ⟨F,hF⟩ := (ht.eventually (Metric.ball_mem_nhds x he)).exists
  refine ⟨F.sup Multiset.card, AntiWick.project F x, ?_, ?_⟩
  · intro μ hμ
    by_cases h : μ ∈ F
    · exact Finset.le_sup h
    exact False.elim (hμ ((AntiWick.project_coeff F x μ).trans (if_neg h)))
  · rw [←dist_eq_norm,dist_comm]
    exact hF

theorem cap_smul {x : Space} {n : ℕ} (hx : ParticleCap x n) (z : ℂ) :
    ParticleCap (z • x) n := by
  intro μ hμ
  apply hx μ
  intro h
  apply hμ
  change z • x μ = 0
  rw [h,smul_zero]

theorem core_gen (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) (x : Space) :
    (corePath s c A N).generator 1 t x = -Complex.I • core s c A N t x := by
  rw [Path.generator_apply,Complex.ofReal_one,mul_one]
  rfl

def levels (s c : ℝ) (A : Finset Site) (a : ℝ) : TorusUnitary.Core.Scale Space a where
  cap n x := ParticleCap x n
  dense := cap_dense
  G n t := (corePath s c A (n+2)).generator 1 t
  rise n t x _ := by
    rw [core_gen]
    exact cap_smul (core_cap _ _ _ _ _ _) _
  C := 3 * (core_bound s c A a).choose
  pos := mul_pos (by norm_num) (core_bound s c A a).choose_spec.1
  growth n t ht x _ := by
    rw [core_gen,norm_smul,norm_neg,Complex.norm_I,one_mul]
    refine ((core s c A (n+2) t).le_opNorm x).trans ?_
    refine mul_le_mul_of_nonneg_right ((core_bound s c A a).choose_spec.2 _ t ht |>.trans ?_)
      (norm_nonneg x)
    push_cast
    linarith only [mul_nonneg (core_bound s c A a).choose_spec.1.le
      (Nat.cast_nonneg (α:=ℝ) n)]

theorem cutoff_agrees (s c : ℝ) (A : Finset Site) (a : ℝ) :
    TorusUnitary.Core.Agrees (levels s c A a) (corePath s c A) (fun _ => 1) atTop := by
  intro n ε he
  filter_upwards [eventually_ge_atTop (n+2)] with N hn t _ x hx
  change ‖(corePath s c A N).generator 1 t x -
    (corePath s c A (n+2)).generator 1 t x‖ ≤ ε * ‖x‖
  rw [core_gen,core_gen,core_stable s c A t (n:=n) hx hn,sub_self,norm_zero]
  positivity
#print axioms cap_dense
#print axioms cap_smul
#print axioms core_gen
#print axioms cutoff_agrees

end ADM.Quantum.Osgood.Quadratic
