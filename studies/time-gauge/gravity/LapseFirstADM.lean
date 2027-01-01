import LapseFirstSupport

/-! # The weak current of the actual ADM determinant insertion -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler
open Cap (α)
variable (z : Q) (X : Vec R)

theorem alpha_dir :
    chart.dir X (α z) = -α z ^ 2 * chart.dir X (g z).v := by
  have e := congrArg (chart.dir X) (Cap.α_unit z)
  have h : chart.dir X 1 = 0 := by
    simp only [Electric.Chart.dir,Derivation.map_one_eq_zero,mul_zero,sum_const_zero]
  rw [chart.dir_mul,chart.dir_add,h,zero_add] at e
  calc
    _ = α z * ((1 + (g z).v) * chart.dir X (α z)) := by
      rw [← mul_assoc,mul_comm (α z),Cap.α_unit,one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left e]; ring

def attenuation (a : R) := a * (2 - a)

theorem alpha_lie :
    -α z ^ 2 * densityRate chart X (g z).v =
      densityRate chart X (α z) - chart.div X * attenuation (α z) := by
  rw [densityRate,densityRate,alpha_dir,attenuation]
  calc
    _ = -α z ^ 2 * (chart.dir X (g z).v + chart.div X * (g z).v) +
        α z * chart.div X * ((1 + (g z).v) * α z - 1) := by
      rw [Cap.α_unit,sub_self,mul_zero,add_zero]
    _ = _ := by ring

theorem response {Ω : Type} [MeasurableSpace Ω] (q : Cap.Ensemble Ω) (l m p : R) (ω : Ω) :
    let Y := (g (q.metricAt ω)).metricShift l m
    q.D l m ω p = -avg (chart.dir Y p * α (q.metricAt ω)) -
      avg (p * (chart.div Y * attenuation (α (q.metricAt ω)))) := by
  intro Y
  change avg (p * region.read (q.metricAt ω) (Cap.current l m)) = _
  rw [Cap.read_current,alpha_lie,mul_sub,map_sub]
  exact congrArg (· - _) (smear_density chart Y ⟨avg,stokes⟩ (α (q.metricAt ω)) p)

theorem attenuation_bound (x : Point) : |eval x (attenuation (α z))| ≤ 1 := by
  have ha := Cap.a_pos (g_positive z x).le
  have hb := Cap.a_le (g_positive z x).le
  rw [attenuation,map_mul,map_sub,map_ofNat,Cap.α_eval]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

#print axioms alpha_dir
#print axioms alpha_lie
#print axioms response
#print axioms attenuation_bound

end ADM.LapseShell.First
