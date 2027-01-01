import TorusGravitonSymbolProjection

/-! # Erasing two traveling labels erases one complete spatial site -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem erase_wave (i : Site) (z : Labels) (b : Bool) :
    erase i z (.inr (i,b)) = 0 := by cases b <;> simp [erase,left,right]

theorem erase_other (z : Labels) {j : Site} (h : j ≠ i) (b : Bool) :
    erase i z (.inr (j,b)) = z (.inr (j,b)) := by simp [erase,left,right,h]

theorem rawQ_erase (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (m : ℝ)
    (i : Site) (z : Labels) : (rawQ β ρ m (erase i z)).2 i = 0 := by
  funext k
  simp [rawQ,sumLabel,diffLabel,erase_wave]

theorem rawP_erase (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (m : ℝ)
    (i : Site) (z : Labels) : (rawP β ρ m (erase i z)).2 i = 0 := by
  funext k
  simp [rawP,sumLabel,diffLabel,erase_wave]

theorem point_freeze (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) :
    phasePoint β ρ w t (erase i z) = freeze i (phasePoint β ρ w t z) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · funext g
    simp [phasePoint,freeze,data,rawQ,TorusAtlas.Clip.bound_hom,erase,left,right,mute_hom]
  · ext j
    by_cases h : site j = i
    · simp only [phasePoint,freeze,data,TorusAtlas.Clip.bound_wave,mute_site _ h,h,rawQ_erase]
      simp
    simp only [phasePoint,freeze,data,mute_other _ h,TorusAtlas.Clip.bound_wave,rawQ,
      sumLabel,diffLabel,erase_other _ h]
  · funext g
    simp [phasePoint,freeze,data,rawP,TorusAtlas.Clip.bound_hom,erase,left,right,mute_hom]
  · ext j
    by_cases h : site j = i
    · simp only [phasePoint,freeze,data,TorusAtlas.Clip.bound_wave,mute_site _ h,h,rawP_erase]
      simp
    simp only [phasePoint,freeze,data,mute_other _ h,TorusAtlas.Clip.bound_wave,rawP,
      sumLabel,diffLabel,erase_other _ h]

#print axioms rawQ_erase
#print axioms rawP_erase
#print axioms point_freeze

end ADM.Quantum.Osgood.Pair
