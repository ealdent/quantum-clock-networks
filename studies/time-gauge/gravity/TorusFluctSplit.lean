import TorusFluctGradient

/-! # Subtract a multiple of the measured energy before estimating the commutator -/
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

def remainder (u : Atlas s c) (t : ℝ) (y : ChartState) :=
  weakClock u y - (-exp (s+t)/c) * vacuumEnergy y

theorem smooth_energy (s a : ℝ) : SmoothOn s a vacuumEnergy :=
  fun _ _ => vacuumEnergy_smooth.contDiffAt

theorem smooth_remainder (w : Window u a) (t : ℝ) :
    SmoothOn s a (remainder u t) := by
  intro y hy
  have hf : ContDiffAt ℝ 2 u.hw y := (w.analytic y hy).contDiffAt
  exact (contDiffAt_const.mul hf).sub (contDiffAt_const.mul vacuumEnergy_smooth.contDiffAt)

theorem jet {r₀ : ChartState} (hd : TorusAtlas.Ball s u.t r₀) :
    energyJet (remainder u t) (weaken r₀) =
      clockJet u r₀ - (-exp (s+t)/c) • vacuumJet r₀ := by
  have hq : HasFDerivAt (weakClock u) (fderiv ℝ (weakClock u) (weaken r₀)) (weaken r₀) :=
    ((weakClock_smooth hd.relaxed).differentiableAt (by norm_num)).hasFDerivAt
  have hp := (vacuumEnergy_smooth.differentiable (by norm_num) (weaken r₀)).hasFDerivAt
  have hr : HasFDerivAt (remainder u t) _ (weaken r₀) := hq.sub (hp.const_mul (-exp (s+t)/c))
  rw [energyJet,hr.fderiv,jet_eq_weak hd]
  rfl

def expense (u : Atlas s c) (d : ChartState) (b : Band) :=
  bandFreq b ^ 2 * magBand (clockJet u d - (-exp d.1 / c) • vacuumJet d) b ^ 2 +
    (1 / bandFreq b ^ 2) * magBand (vacuumJet d) b ^ 2

theorem tally (f : Band → ℝ) (hf : ∀ i, 0 ≤ f i) (S : Finset Site) :
    ∑ j : Mode S, f (band (embed S j)) ≤ 2 * bandTotal S f := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,bandTotal,mul_add]
  conv_rhs => rhs; rhs; rw [← Finset.sum_attach]
  apply add_le_add
  · change (∑ g : Fin 5, f (.inl g)) ≤ _
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => hf _) (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    change (∑ _b : Bool, f (.inr i.val)) ≤ 2 * f (.inr i.val)
    simp [two_mul]

#print axioms smooth_energy
#print axioms smooth_remainder
#print axioms jet
#print axioms tally

end ADM.Quantum.Osgood.Noise
