import LatticeExactBudget
import LatticeLiftSplit
import EinsteinKineticDet

/-! # A small periodic amplitude and the exact determinant polynomial -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

open LatticeLift
variable {h : Tensor R} {F G : ℝ → R}

def amp (δ s : ℝ) := δ * Real.sin s

theorem amp_near {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ s, p (amp δ s) := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with δ hδ s
  apply hb
  simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hδ ⊢
  rw [amp,abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hδ

def quadratic (h : Tensor R) := (-1/2 : ℝ) • diag (act h h)

theorem quadratic_trig (hh : Transverse h) : Trig (quadratic h) := by
  exact (Trig.all fun i => Trig.all fun j =>
    (hh.trig i j).mul (hh.trig j i)).scale _

theorem determinant_trig (hh : Transverse h) : Trig (det h) := by
  let E := hh.trig
  exact (((E 0 0).mul (((E 1 1).mul (E 2 2)).sub ((E 1 2).mul (E 2 1)))).sub
    ((E 0 1).mul (((E 1 0).mul (E 2 2)).sub ((E 1 2).mul (E 2 0))))).add
    ((E 0 2).mul (((E 1 0).mul (E 2 1)).sub ((E 1 1).mul (E 2 0))))

theorem square_remainder (hh : Transverse h) :
    ∀ᶠ t in 𝓝 (0:ℝ), (vol h t)^2 - 1 =
      (t • (1:R))^2 * quadratic h + (t • (1:R))^3 * det h := by
  have he := hh.trace
  rw [pair_delta] at he
  filter_upwards [path_q hh.sym] with t ht
  have htg : t • h = (t • (1:R)) • h := by
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,smul_mul_assoc,one_mul]
  have eq : (vol h t)^2 = det (delta + (t • (1:R)) • h) := by
    rw [← htg,← ht,sq]
    exact g_square _
  have e := EinsteinKinetic.det_newton h (t • (1:R))
  rw [he] at e
  rw [eq,quadratic]
  apply eval_ext
  intro x
  have u := congrArg (eval x) e
  simp only [map_mul,map_ofNat,map_sub,map_add,map_pow,map_zero,map_one,map_smul,smul_eq_mul] at u ⊢
  linear_combination u/2

#print axioms amp_near
#print axioms square_remainder

end ADM.Quantum.LatticeExact
