import TorusFluctBudget
import TorusFluctComm

/-! # Scale and subtract full anti-Wick forms -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}

open AntiWick.Infinite (operator_inner operator_sub)
open MeasureTheory

def times {ι : Type} (r : ℝ) (F : Probe ι) : Probe ι where
  value z := r * F.value z
  cap := |r| * F.cap
  measurable := measurable_const.mul F.measurable
  bounded z := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (F.bounded z) (abs_nonneg r)

theorem times_op (r : ℝ) (F : Probe AllMode) : (times r F).op = (r:ℂ) • F.op := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  unfold Probe.op
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,operator_inner,operator_inner,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [times,Complex.ofReal_mul]
  ring

theorem times_mean (r : ℝ) (F : Probe AllMode) (x : Fock AllMode) :
    expect (times r F).op x = r * expect F.op x := by
  rw [times_op,expect,expect,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]

theorem sub_op {A B D : Probe AllMode} (h : ∀ z, D.value z = A.value z - B.value z) :
    D.op = A.op - B.op := by
  have hb : ∀ z, |A.value z - B.value z| ≤ D.cap := fun z => by rw [← h]; exact D.bounded z
  unfold Probe.op
  rw [operator_sub _ _ _ _ _ _ hb]
  congr 1
  exact funext h

theorem cancel (r h : ℝ) (A B : Fock AllMode →L[ℂ] Fock AllMode) :
    bracket h (A - (r:ℂ) • B) B = bracket h A B := by
  rw [bracket,bracket,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sub_sub_sub_cancel_right]

#print axioms times_op
#print axioms times_mean
#print axioms sub_op
#print axioms cancel

end ADM.Quantum.Osgood.Noise
