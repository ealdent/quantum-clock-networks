import TorusGravitonSymbolErase

/-! # Exact mass, stiffness and vacuum energy split for a traveling pair -/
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

theorem split_modes (i : Site) (x : Coord) (f : Index → ℝ)
    (hs : Summable fun j => (f j * coefficient (mute i x).2 j)^2) :
    (∑' j, (f j * coefficient x.2 j)^2) =
      (∑' j, (f j * coefficient (mute i x).2 j)^2) +
      ((f (idx i 0) * coefficient x.2 (idx i 0))^2 +
       (f (idx i 1) * coefficient x.2 (idx i 1))^2) := by
  apply HasSum.tsum_eq
  apply (hs.hasSum.add ((hasSum_ite_eq (idx i 0) _).add (hasSum_ite_eq (idx i 1) _))).congr_fun
  intro j
  by_cases h : site j = i
  · rw [as_site h]
    generalize j.2.2 = k
    have he : idx i 0 ≠ idx i 1 := by simp [idx]
    fin_cases k <;> simp [coefficient,mute_selected,he,Ne.symm he]
  have he (k : Fin 2) : j ≠ idx i k := fun e => h (congrArg site e)
  simp [he,coefficient,mute_other _ h]

theorem mute_mass (i : Site) (x : Coord) :
    physicalMass (weakCoord x) = physicalMass (weakCoord (mute i x)) +
      bandSquare x (.inr i) := by
  rw [physicalMass_apply,physicalMass_apply,mute_hom,add_assoc]
  exact congrArg (_ + ·) (by
    simpa only [one_mul,bandSquare,bandRead] using
      split_modes i x (fun _ => 1) (by simpa only [one_mul] using comoving_sum (mute i x)))

theorem mute_stiffness (i : Site) (x : Coord) :
    stiffness (weakCoord x) = stiffness (weakCoord (mute i x)) +
      siteFreq i ^ 2 * bandSquare x (.inr i) := by
  have hs (y : Coord) : Summable (fun j => (K j * coefficient y.2 j)^2) := by
    let g := (ContinuousLinearMap.apply ℝ ℝ (weakCoord y)).comp
      (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) (weakCoord y))
    simp only [← gradientMode_eval,sq]
    exact ((mass_sum gradientMode_norm).hasSum.map g g.continuous).summable
  rw [stiffness_value,stiffness_value,split_modes i x K (hs _)]
  rw [bandSquare,bandRead,mul_add,mul_pow,mul_pow]
  rfl

theorem mass_split (i : Site) (d : ChartState) :
    comovingSq d = comovingSq (freeze i d) + pairSquare d (.inr i) := by
  rw [comovingSq,comovingSq,mute_mass i d.2.1,mute_mass i d.2.2,freeze,pairSquare]
  dsimp only
  ring

theorem energy_split (i : Site) (d : ChartState) :
    vacuumEnergy (weaken d) = vacuumEnergy (weaken (freeze i d)) +
      (1+siteFreq i^2) * bandSquare d.2.1 (.inr i) +
      inertia d.1 * bandSquare d.2.2 (.inr i) := by
  rw [vacuumEnergy_eval,vacuumEnergy_eval,mute_mass i d.2.1,mute_mass i d.2.2,
    mute_stiffness i d.2.1,freeze]
  dsimp only
  ring

theorem spectator_le (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) : spectator β ρ w i t z ≤ energy β ρ w t z := by
  rw [spectator,energy,energy,point_freeze,energy_split i (phasePoint β ρ w t z)]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (bandSquare_pos _ _)))
    (le_add_of_nonneg_right (mul_nonneg (inertia_pos _).le (bandSquare_pos _ _)))

#print axioms mute_mass
#print axioms mute_stiffness
#print axioms mass_split
#print axioms energy_split
#print axioms spectator_le

end ADM.Quantum.Osgood.Pair
