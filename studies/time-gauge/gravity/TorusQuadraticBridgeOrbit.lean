import TorusQuadraticBridgeBase

/-! Residual torus invariance of the positive finite comparison energies. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c l t L : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site}

open TorusSpace (Point)
open TorusAtlas (includeFinite)
open TorusAtlas.Clip (spin_length spin_decode sqLength)
open LatticeAtlas (toSequence toSequence_coeff)

private theorem index_pair (S : Finset Site) (x : LatticeChart.Coord S) (r : Site → ℝ) :
    (∑' i, (r (site i) * coefficient (toSequence S x) i)^2) =
    ∑ i : ↥S, r i.val ^ 2 * sqLength (x i) := by
  classical
  let f : ↥S × Fin 2 → Index := fun b => idx b.1.val b.2
  have hf : Function.Injective f := by
    intro y z h
    obtain ⟨h₁,h₂⟩ := (LatticeCharge.index_eq _ _ _ _).mp h
    exact Prod.ext (Subtype.ext h₁) h₂
  rw [tsum_eq_sum (s := Finset.univ.image f), Finset.sum_image hf.injOn,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f,toSequence_coeff,LatticeChart.extend_at _ _ i.property,Fin.sum_univ_two,
      sqLength,mul_pow,mul_add]
    rfl
  intro j hj
  have h : site j ∉ S := fun h => hj (Finset.mem_image.mpr
    ⟨(⟨site j,h⟩,j.2.2),Finset.mem_univ _,rfl⟩)
  rw [toSequence_coeff]
  simp [site] at h
  simp [LatticeChart.extend,h]

private theorem pair_spin (x : LatticeChart.Coord S) (r : Site → ℝ) (p : Point) :
    (∑' i, (r (site i) * coefficient (toSequence S (LatticeChart.orbit p x)) i)^2) =
    ∑' i, (r (site i) * coefficient (toSequence S x) i)^2 := by
  rw [index_pair,index_pair]
  exact Finset.sum_congr rfl fun i _ => by rw [spin_decode,spin_length]

private theorem mass_spin (x : LatticeChart.Coord S) (p : Point) :
    (∑' i, coefficient (toSequence S (LatticeChart.orbit p x)) i ^ 2) =
    ∑' i, coefficient (toSequence S x) i ^ 2 := by
  simpa only [one_mul] using pair_spin x (fun _ => 1) p

theorem quad_eval (l : ℝ) (d : ChartState) :
    quad l (weaken d) = stiffness (weakCoord d.2.1) + l * physicalMass (weakCoord d.2.1) +
      inertia d.1 * physicalMass (weakCoord d.2.2) := rfl

theorem quad_action (l : ℝ) (d : TorusModuli.Input S) (p : Point) :
    quad l (weaken (includeFinite S (TorusQuantum.action p d))) =
    quad l (weaken (includeFinite S d)) := by
  simp only [quad_eval,TorusAtlas.includeFinite_apply,TorusQuantum.action,TorusQuantum.orbit,
    physicalMass_apply,stiffness_value,mass_spin]
  exact congrArg (fun v => v + _ + _) (pair_spin d.2.1.2 siteFreq p)

theorem quad_turn (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (S : Finset Site) (l t : ℝ) (j : I) (τ : ℝ) (z : Labels) :
    quad l (weaken (cutoff S (Noise.phasePoint β ρ w t
      (AntiWick.turn (AntiWick.Infinite.component j) τ z)))) =
    quad l (weaken (cutoff S (Noise.phasePoint β ρ w t z))) := by
  simp only [Noise.phasePoint,TorusAtlas.cutoff_eq,ContinuousLinearMap.comp_apply,
    TorusAtlas.Clip.turned,quad_action]

#print axioms quad_action
#print axioms quad_turn
end ADM.Quantum.Osgood.Quadratic
