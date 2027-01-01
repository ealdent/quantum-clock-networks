import LapseOneLaw
import LapseCapEnsemble

/-! # A smooth ADM ensemble has no occupied ray pair -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
open Wheeler
variable {u : Cap.Ensemble Ω} {x : Point}
theorem metric_smooth (u : Cap.Ensemble Ω) (z : Ω) (e : R) :
    SmoothAt (field u.volume z) e := by
  refine ⟨e * Cap.α (u.metricAt z),fun p => ?_⟩
  change u.A z (p*e) = _
  rw [u.value,Cap.value, mul_assoc,mul_comm p]

theorem metric_pos (he : Window l e r) (hx : eval x e ≠ 0) (u : Cap.Ensemble Ω) (z : Ω) :
    0 < exposed u.volume l e r z := by
  rw [exposed,u.exact,← smul_eq_mul,← map_smul]
  refine avg_pos_of_point _ (fun y => ?_) x ?_
  · rw [map_smul,smul_eq_mul,map_mul,← mul_assoc]
    exact mul_nonneg (he.nonneg_sq y) (Cap.γ_positive _ _).le
  · rw [map_smul,smul_eq_mul,map_mul,← mul_assoc]
    exact mul_pos (he.sign_sq _ hx) (Cap.γ_positive _ _)

theorem metric_zero [CompleteSpace F] (h : Normal s u.volume l)
    (he : Window l e r) (hx : eval x e ≠ 0) (hk : k ≠ 0) (hκ : κ ≠ 0)
    (ht : Pair s u.volume l κ e k) : s.ψ.val = 0 := by
  apply Lp.ext
  filter_upwards [h.no_smooth he hk hκ ht,Lp.coeFn_zero F 2 μ] with z hz hz'
  rw [hz',Pi.zero_apply]
  by_contra hy
  exact ((he.exposed_pos _ _).mp (metric_pos he hx u z)) (hz hy (metric_smooth u z e))
#print axioms metric_smooth
#print axioms metric_pos
#print axioms metric_zero

end ADM.LapseShell.One
