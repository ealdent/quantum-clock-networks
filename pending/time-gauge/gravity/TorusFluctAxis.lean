import TorusOrbitEnergy
import TorusFluctComm

/-! # Uniform control of the clipped derivatives of a physical test -/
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

def band : AllMode → Band
  | .inl g => .inl g
  | .inr (i,_) => .inr i

def axisFactor (ρ : TorusQuantum.Width) : ℝ := 2 + Real.sqrt 2 / ρ.val + Real.sqrt 2 * ρ.val

theorem factor_pos (ρ : TorusQuantum.Width) : 0 < axisFactor ρ := by
  have hp := ρ.property
  unfold axisFactor
  positivity

theorem raw (hw : ∀ i, β.width i = 1) (hj : ClipBound a J)
    (ρ : TorusQuantum.Width) (z : Labels) (i : AllMode) (L : Differential) :
    |L (rawDirection β ρ a z i 1)| ≤ (axisFactor ρ * J) * magBand L (band i) ∧
    |L (rawDirection β ρ a z i Complex.I)| ≤ (axisFactor ρ * J) * magBand L (band i) := by
  let x := rawQ β ρ 1 z
  let p := rawP β ρ 1 z
  have hr := ρ.property
  have h1 : 0 ≤ Real.sqrt 2 / ρ.val := by positivity
  have h2 : 0 ≤ Real.sqrt 2 * ρ.val := by positivity
  have h3 : 2 ≤ axisFactor ρ := by unfold axisFactor; linarith only [h1,h2]
  rcases i with g|⟨i,b⟩
  · have hq : rawDirection β ρ a z (.inl g) 1 =
        (Real.sqrt 2/ρ.val) • ((0,clipSingle a x g,0) : ChartState) := by
      simp [x,rawDirection,shearX,shearP]
    have hp : rawDirection β ρ a z (.inl g) Complex.I =
        (Real.sqrt 2*ρ.val) • ((0,0,clipSingle a p g) : ChartState) := by
      simp [p,rawDirection,shearX,shearP]
    simp only [hq,hp,map_smul,smul_eq_mul,band]
    rw [abs_mul,abs_of_nonneg h1,abs_mul (Real.sqrt 2 * ρ.val),abs_of_nonneg h2,
      mul_assoc (axisFactor ρ)]
    exact ⟨mul_le_mul (by unfold axisFactor; linarith only [h2]) (hj.both L x (.inl g) 0).1
       (abs_nonneg _) (factor_pos _).le,
      mul_le_mul (by unfold axisFactor; linarith only [h1]) (hj.both L p (.inl g) 0).2
       (abs_nonneg _) (factor_pos _).le⟩
  have hb : |chirality b| = 1 := by cases b <;> norm_num [chirality]
  have hc : 2 * (J * magBand L (.inr i)) ≤ axisFactor ρ * J * magBand L (.inr i) := by
    rw [mul_assoc (axisFactor ρ)]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hj.nonnegative (magBand_nonneg _ _))
  rw [real_wave_axis,imag_wave_axis]
  simp only [band,hw,inv_one,mul_one,one_smul,map_smul,smul_eq_mul,map_add]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,hb,one_mul]
    exact (add_le_add (hj.both L x (.inr i) 0).1 (hj.both L p (.inr i) 1).2).trans
      (by rw [← two_mul]; exact hc)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,hb,one_mul]
  exact (add_le_add (hj.both L x (.inr i) 1).1 (hj.both L p (.inr i) 0).2).trans
    (by rw [← two_mul]; exact hc)

#print axioms factor_pos
#print axioms raw

end ADM.Quantum.Osgood.Noise
