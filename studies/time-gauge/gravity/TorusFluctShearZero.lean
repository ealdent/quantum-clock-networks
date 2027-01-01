import TorusFluctShearBase

/-! # Exact spectator energies and independence of a single selected site -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Ball Coord shearUnit weaken weakCoord)
open TorusAtlas.Clip (Slots slots Window domain domain_iff data rawQ rawP single)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m B C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ : ChartState} {j : Fin 5} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def mute (j : Fin 5) (x : Coord) : Coord := (Function.update x.1 j 0,x.2)

def freeze (j : Fin 5) (d : ChartState) : ChartState := (d.1,mute j d.2.1,mute j d.2.2)

theorem mute_self (j : Fin 5) (x : Coord) : (mute j x).1 j = 0 := by simp [mute]
theorem mute_other {k j : Fin 5} (x : Coord) (h : k ≠ j) :
    (mute j x).1 k = x.1 k := Function.update_of_ne h _ _

theorem mute_mass (j : Fin 5) (x : Coord) :
    physicalMass (weakCoord x) = physicalMass (weakCoord (mute j x)) + (x.1 j)^2 := by
  rw [physicalMass_apply,physicalMass_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun k => (mute j x).1 k ^ 2) (Finset.mem_univ j)]
  have h : ∑ k ∈ Finset.univ.erase j, (mute j x).1 k ^ 2 =
      ∑ k ∈ Finset.univ.erase j, x.1 k ^ 2 :=
    Finset.sum_congr rfl fun k hk => by rw [mute_other _ (Finset.mem_erase.mp hk).1]
  rw [h,mute_self,show (mute j x).2 = x.2 from rfl]
  ring

theorem mute_stiffness (j : Fin 5) (x : Coord) :
    stiffness (weakCoord (mute j x)) = stiffness (weakCoord x) := by
  rw [stiffness_value,stiffness_value]
  rfl

theorem mass_split (j : Fin 5) (d : ChartState) :
    comovingSq d = comovingSq (freeze j d) + (d.2.1.1 j)^2 + (d.2.2.1 j)^2 := by
  rw [comovingSq,comovingSq,mute_mass j d.2.1,mute_mass j d.2.2,freeze]
  dsimp only
  ring

theorem energy_split (j : Fin 5) (d : ChartState) :
    vacuumEnergy (weaken d) = vacuumEnergy (weaken (freeze j d)) +
      (d.2.1.1 j)^2 + inertia d.1 * (d.2.2.1 j)^2 := by
  rw [vacuumEnergy_eval,vacuumEnergy_eval,mute_mass j d.2.1,mute_mass j d.2.2,freeze]
  dsimp only
  rw [mute_stiffness]
  ring

theorem point_freeze (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (t : ℝ) (z : Labels) :
    phasePoint β ρ w t (erase j z) = freeze j (phasePoint β ρ w t z) := by
  have hh {g : Fin 5} (hg : g ≠ j) : erase j z (.inl g) = z (.inl g) := by simp [erase,hg]
  have hx (i : LatticeCharge.Site) (k : Bool) : erase j z (.inr (i,k)) = z (.inr (i,k)) := by
    simp [erase]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · funext g
    by_cases hg : g = j
    · subst g
      simp [phasePoint,freeze,data,rawQ,TorusAtlas.Clip.bound_hom,erase,mute_self]
    simp [phasePoint,freeze,data,rawQ,TorusAtlas.Clip.bound_hom,mute_other _ hg,hh hg]
  · ext i
    simp [phasePoint,freeze,data,rawQ,mute,TorusAtlas.Clip.bound_wave,
      TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,hx]
  · funext g
    by_cases hg : g = j
    · subst g
      simp [phasePoint,freeze,data,rawP,TorusAtlas.Clip.bound_hom,erase,mute_self]
    simp [phasePoint,freeze,data,rawP,TorusAtlas.Clip.bound_hom,mute_other _ hg,hh hg]
  · ext i
    simp [phasePoint,freeze,data,rawP,mute,TorusAtlas.Clip.bound_wave,
      TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,hx]

theorem spectator_le (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (t : ℝ) (z : Labels) : spectator β ρ w j t z ≤ energy β ρ w t z := by
  rw [spectator,energy,energy,point_freeze,energy_split j (phasePoint β ρ w t z)]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (mul_nonneg (inertia_pos _).le (sq_nonneg _)))

#print axioms mass_split
#print axioms energy_split
#print axioms point_freeze
#print axioms spectator_le

end ADM.Quantum.Osgood.Noise
