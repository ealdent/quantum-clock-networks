import TorusFluctLimits

/-! # Variation of the positive energy expectation in the unreduced tower -/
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

open AntiWick.Infinite (diagonal diagonal_integrable)
open MeasureTheory

theorem positive {F : Probe AllMode} (hf : ∀ z, 0 ≤ F.value z) (x : Fock AllMode) :
    0 ≤ expect F.op x := by
  rw [expect,Probe.op,AntiWick.Infinite.diagonal,Complex.ofReal_re]
  exact integral_nonneg fun z => mul_nonneg (hf z) (sq_nonneg _)

theorem ordered {F G : Probe AllMode} (h : ∀ z, F.value z ≤ G.value z) (x : Fock AllMode) :
    expect F.op x ≤ expect G.op x := by
  rw [expect,expect,Probe.op,Probe.op,AntiWick.Infinite.diagonal,AntiWick.Infinite.diagonal,Complex.ofReal_re,Complex.ofReal_re]
  exact integral_mono (diagonal_integrable _ F.measurable F.bounded x)
    (diagonal_integrable _ G.measurable G.bounded x)
    fun z => mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)

theorem meter_positive (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (x : Fock AllMode) : 0 ≤ expect (meter β ρ w t).op x :=
  positive (fun z => by rw [meter_value]; exact vacuumEnergy_pos _) x

theorem meter_deriv (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) : HasDerivAt (fun q => (meter β ρ w q).op)
      ((-4 * inertia (s+t)) • (mom β ρ w).op) t := by
  have hd : HasDerivAt (fun r => inertia s - inertia (s+r)) (4 * inertia (s+t)) t := by
    unfold inertia
    convert (((((hasDerivAt_id' t).const_add s).const_mul (-4)).exp).const_mul 4).const_sub
      (4 * exp (-4*s)) using 1
    ring
  simp only [meter_op]
  convert (hd.smul_const (mom β ρ w).op).const_sub (start β ρ w).op using 1
  rw [neg_mul,neg_smul]

theorem meter_bound (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (x : Fock AllMode) :
    |expect ((-4 * inertia (s+t)) • (mom β ρ w).op) x| ≤
      4 * expect (meter β ρ w t).op x := by
  have h := ordered (F:=times (inertia (s+t)) (mom β ρ w)) (meter_momentum β ρ w t) x
  rw [times_mean] at h
  have h0 : 0 ≤ expect (mom β ρ w).op x := positive (fun _ => physicalMass_pos _) x
  rw [← Complex.coe_smul,← times_op,times_mean,abs_mul,abs_mul,abs_neg,
    abs_of_pos (inertia_pos _),abs_of_nonneg h0,abs_of_pos (by norm_num : (0:ℝ)<4),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms positive
#print axioms ordered
#print axioms meter_positive
#print axioms meter_deriv
#print axioms meter_bound

end ADM.Quantum.Osgood.Noise
