import TorusFluctAxis

/-! # Realizing a weak chart observable as a differentiable finite symbol -/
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

abbrev SmoothOn (s a : ℝ) (e : ChartState → ℝ) :=
  ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y

structure Realizes (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (S : Finset Site) (t : ℝ) (e : ChartState → ℝ) (F : Probe (Mode S)) : Prop where
  profile : F.value = e ∘ stage β ρ w S t
  cont : ContDiff ℝ 2 F.value
  bdd : BddTwo F

theorem realize (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (S : Finset Site)
    (ht : |t| ≤ a) (he : SmoothOn s a e) :
    ∃ F, Realizes β ρ w S t e F := by
  obtain ⟨P,hP⟩ := smooth_trial β ρ w le_rfl he S
  exact ⟨P.val t,(hP t ht).1,(P.jet t ht).contDiff,(P.zjet ht).probe⟩

def slicePoint (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (S : Finset Site) (t : ℝ) (z : Labels) := cutoff S (rawState β ρ w t z)

theorem slice_inside (w : Window u a) (ht : |t| ≤ a) (z : Labels) :
    slicePoint β ρ w S t z ∈ domain s a := cutoff_mem _ (raw_inside w ht z)

variable {F : Probe (Mode S)}

theorem Realizes.apply (h : Realizes β ρ w S t e F) (z : Labels) :
    F.value (z ∘ embed S) = e (weaken (slicePoint β ρ w S t z)) := by
  rw [h.profile,Function.comp_apply,stage_apply]
  rfl

theorem Realizes.quad (h : Realizes β ρ w S t e F)
    (ht : |t| ≤ a) (he : SmoothOn s a e) (z : Labels) (i : Mode S) (v : ℂ) :
    quadrature 1 F i v (z ∘ embed S) =
      energyJet e (weaken (slicePoint β ρ w S t z))
        (rawDirection β ρ a z (embed S i) v) / Real.sqrt 2 := by
  rw [germ_quadrature h.cont Filter.EventuallyEq.rfl,h.profile,test_axis β ρ w ht he]
  rfl

#print axioms realize
#print axioms slice_inside
#print axioms Realizes.apply
#print axioms Realizes.quad

end ADM.Quantum.Osgood.Noise
