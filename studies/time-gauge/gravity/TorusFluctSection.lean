import TorusFluctScalar
import TorusFluctShearBase

/-! # A uniform physical energy inequality at each spatial cutoff -/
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

variable {F G : Probe (Mode S)}

def full (β : ScaleTT.Frame) (G : Probe (Mode S)) : Probe AllMode :=
  (G.dilate β.unit).extend (embed S)

theorem full_value (hg : Realizes β ρ w S t e G) (z : Labels) :
    (full β G).value z = e (weaken (cutoff S (phasePoint β ρ w t z))) := by
  rw [phasePoint,unit_data (β:=β) rfl]
  exact hg.apply (β.unit • z)

theorem sub_value (hf : Realizes β ρ w S t (remainder u t) F)
    (hg : Realizes β ρ w S t vacuumEnergy G) (ht : |t| ≤ a) :
    (full β F).op = (clockPart β ρ w S t).op - ((-exp (s+t)/c : ℝ):ℂ) • (full β G).op := by
  rw [← times_op]
  refine sub_op fun z => ?_
  change (full β F).value z = (-4/c) * TorusAtlas.Clip.part β ρ w S β.unit
    (TorusAtlas.Clip.time s a (s+t)) z - (-exp (s+t)/c) * (full β G).value z
  rw [full_value hf,full_value hg,TorusAtlas.Clip.time_eq (by simpa using ht : |s+t-s| ≤ a)]
  rfl

theorem section_estimate (hg : Realizes β ρ w S t vacuumEnergy G)
    (ht : |t| ≤ a) (hw : ∀ i, β.width i = 1) (hj : ClipBound a J) (hb : Within u a B)
    (x : Fock AllMode) :
    |expect (bracket β.hbar (clockPart β ρ w S t).op (full β G).op) x| ≤
      budget ρ J B * expect (full β G).op x := by
  obtain ⟨F,hf⟩ := realize β ρ w S ht (smooth_remainder w t)
  have he : |expect (bracket β.hbar (full β F).op (full β G).op) x| ≤
      expect (times (budget ρ J B) (full β G)).op x :=
    Fluct.tower_comm (F:=(hf.bdd.dilate β.positive.le).symbol)
      (G:=(hg.bdd.dilate β.positive.le).symbol)
      (C:=times (budget ρ J B) (G.dilate β.unit)) β.hbar_pos
      (fun i => (weight_pos S i).le) (fun i => one_div_nonneg.mpr (weight_pos S i).le)
      (fun i => by rw [mul_one_div,div_self (weight_pos S i).ne'])
      (total_cost hf hg ht hw hj hb) (embed S) x
  rwa [sub_value hf hg ht,cancel,times_mean] at he

#print axioms full_value
#print axioms sub_value
#print axioms section_estimate

end ADM.Quantum.Osgood.Noise
