import ScalarWardWords
import VolumeDensity
import DensityCovModels

/-!
# Consecutive exterior products and their natural scalar-lapse actions
Each step is equivariant, including the integral of the top form.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

def grad : R →ₗ[ℝ] Drift where
  toFun f i := chart.d i f
  map_add' _ _ := by funext i; rw [map_add]; rfl
  map_smul' _ _ := by funext i; rw [Derivation.map_smul]; rfl

theorem grad_at (f : R) (i : Axis) : grad f i = chart.d i f := rfl

def cov (X U : Drift) : Drift :=
  fun i => chart.dir X (U i) + ∑ j, U j * chart.d i (X j)

theorem cov_grad (X : Drift) (f : R) : cov X (grad f) = grad (act X f) := by
  funext i
  simp only [cov,grad_at,act,Electric.Chart.dir,map_sum,Derivation.leibniz,smul_eq_mul,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [chart.commute i j]

theorem cov_mul (X U : Drift) (f : R) :
    cov X (f • U) = f • cov X U + act X f • U := by
  funext i
  simp only [cov,Pi.smul_apply,smul_eq_mul,Pi.add_apply,chart.dir_mul,
    mul_assoc,← Finset.mul_sum]
  change _ = f * (chart.dir X (U i) + _) + chart.dir X f * U i
  ring

theorem cross_lie (X U V : Drift) :
    chart.drag X (Electric.cross U V) = Electric.cross (cov X U) V + Electric.cross U (cov X V) := by
  funext i
  fin_cases i <;>
    simp [cov,Electric.Chart.drag,Electric.Chart.br,Electric.Chart.div,
      Electric.cross,Electric.Chart.dir,Derivation.leibniz,Fin.sum_univ_three] <;> ring

theorem top_zero (X : Drift) (u : R) :
    avg (act X u + chart.div X*u) = 0 := by
  have h : avg (chart.div (u • X)) = 0 := by
    simp only [Electric.Chart.div,map_sum,stokes,Finset.sum_const_zero]
  rw [chart.div_mul] at h
  rw [add_comm,mul_comm]
  exact h

theorem top_pair (X U V : Drift) :
    avg (dot (cov X U) V) + avg (dot U (chart.drag X V)) = 0 := by
  rw [← map_add]
  convert top_zero X (dot U V) using 2
  change _ = chart.dir X _ + _
  simp [cov,Electric.Chart.drag,Electric.Chart.br,Electric.Chart.div,dot,
    Electric.Chart.dir,Derivation.leibniz,Fin.sum_univ_three]
  ring

theorem scalar_pair (X : Drift) (f g : R) :
    avg (act X f * g) + avg (f * (act X g + chart.div X*g)) = 0 := by
  rw [← map_add]
  convert top_zero X (f*g) using 2
  change chart.dir X f * g + f * (chart.dir X g + _) = chart.dir X (f*g) + _
  rw [chart.dir_mul]
  ring

def zeroLie (X : Drift) : Module.End ℝ R where
  toFun := act X
  map_add' := act_add X
  map_smul' c f := by
    simp only [act,Derivation.map_smul,mul_smul_comm,Finset.smul_sum]
    rfl

def topLie (X : Drift) : Module.End ℝ R :=
  zeroLie X + LinearMap.mul ℝ R (chart.div X)

def oneLie (X : Drift) : Module.End ℝ Drift where
  toFun := cov X
  map_add' U V := by
    funext i
    simp only [cov,Pi.add_apply,chart.dir_add,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' c U := by
    funext i
    simp only [cov,Pi.smul_apply,Electric.Chart.dir,Derivation.map_smul,smul_mul_assoc,
      mul_smul_comm,Finset.smul_sum,smul_add]
    rfl

def twoLie (X : Drift) : Module.End ℝ Drift where
  toFun := chart.drag X
  map_add' := chart.drag_add X
  map_smul' c f := chart.drag_smul X f c

theorem wedge_row (X : Drift) (f : R) (v : Drift) :
    avg (dot (grad (act X f)) v) + avg (dot (grad f) (chart.drag X v)) = 0 := by
  rw [← cov_grad]
  exact top_pair X _ _

#print axioms cov_grad
#print axioms cross_lie
#print axioms top_pair
end ADM.Quantum.ScalarWard.Four
