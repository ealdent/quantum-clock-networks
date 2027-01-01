import NormalWaveMomentum
import NormalMatterNoGo

/-! # The ordinary ADM Hamiltonian has exactly the required force, for any interaction -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

theorem slide_label (f : R) (a : L) (z : Q) :
    region.calculus.value z ((slide f).S a) = avg (region.velocity z a (pack (0,f))) := by
  rw [(slide f).value,slide_X,region.euler]
  rfl

theorem pilot_fixed {a : L} (h : Pilot a) (f : R) :
    move (mult a) (Calculus.D (slide f)) = 0 := by
  have e : ∀ z, region.calculus.value z ((slide f).S a) =
      0 * region.calculus.value z (1:L) := by
    intro z
    rw [slide_label,zero_mul]
    suffices region.velocity z a (pack (0,f)) = 0 by rw [this,map_zero]
    cases h with
    | vol => exact vertical_v _ _
    | sq => rw [squareDensity,Region.velocity_mul,vertical_v,zero_mul,mul_zero,zero_add]
    | inv => exact vertical_w _ _
    | tr =>
      simp only [metricTrace,diag,velocity_sum,velocity_q,project_pack (0,f) (fun _ _ => rfl),
        unpack_pack,Pi.zero_apply,Finset.sum_const_zero]
  rw [move_swap,shift_read,wave_labels.same _ _ _ e,Complex.ofReal_zero,zero_smul]
  module

theorem spatial_value (z : Q) (f : R) :
    region.read z (spatialForce (metricCoeff metric.v) f) =
      (g z).v * dot (grad chart f) (applyVec (g z).b (grad chart (phi z))) := by
  rw [dot_sym (g z).sb]
  simp only [spatialForce,metricCoeff,map_sum,map_mul,Region.read_space,read_scalar,
    Region.read_const,read_v,read_b,dot,grad,applyVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem force_value (u : Interaction) (r : ℝ) (f : R) (z : Q) :
    region.calculus.value z ((slide f).S (normal u r 1).U) =
    region.calculus.value z (spatialForce (metricCoeff metric.v) f + matter metric.v u f) := by
  rw [slide_label,region.euler]
  change pairing (region.mom z (potentialDensity u r 1)) (pack (0,f)) = avg (region.read z _)
  have hz : both (g z).b 0 = 0 := by rw [both_act,zero_act,act_zero]
  have hd : (g z).divCov 0 = 0 := by
    funext i
    simp [Metric.divCov,Metric.cov,dT,act_zero,zero_act]
  have ha : applyVec (g z).b (grad chart 0) = 0 := by
    funext i
    simp [applyVec,grad]
  have ho : dot (grad chart 1) 0 = 0 := by simp [dot]
  rw [derivative_potential,project_pack _ (fun _ _ => rfl),unpack_pack]
  simp only [Metric.dPotential,hz,Metric.potentialLocal,Metric.dv,ADM.pair_zero,zero_pair,
    hd,ha,sub_zero,smul_zero,ho,mul_zero,zero_mul,zero_add,add_zero,one_mul]
  rw [map_add (region.read z),spatial_value,matter,map_mul (region.read z),read_v,
    map_mul (region.read z),Region.read_const,add_comm]
  rfl

theorem wave_force (u : Interaction) (r : ℝ) (f : R) :
    move (H u r 1) (Calculus.D (slide f)) =
    (-1:ℂ) • (mult (spatialForce (metricCoeff metric.v) f) + mult (matter metric.v u f)) := by
  have e := wave_labels.same _ _ 1 (fun z => (force_value u r f z).trans (one_mul _).symm)
  rw [Complex.ofReal_one,one_smul,mult_add] at e
  rw [move_swap,H_base,move_add,vertical_kinetic,zero_add,shift_read,e]
  module

theorem wave_dynamics (u : Interaction) (r : ℝ) : MatterDynamics (H u r 1) mult u := by
  refine ⟨canonical_force_symbol u r,?_,?_,?_⟩
  · intro a ha f
    rw [wave_momentum,pilot_fixed ha]
  · intro a _ f
    rw [wave_momentum,wave_force,move_smul,move_add,wave_move,wave_move,zero_add,smul_zero]
  · intro f
    rw [wave_momentum,wave_force]

theorem wave_matter_trivial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {j : Wave →ₗ[ℂ] E} {u : Interaction} {r : ℝ}
    (h : (setup (H u r 1) mult).Realized j) (q : ∀ f, Sym j (mult (fieldTest f)))
    {s : ℕ} (o : OrderBound j (fun n => mult (fieldTest (mode n))) s) : j = 0 :=
  (wave_dynamics u r).trivial h q o
#print axioms slide_label
#print axioms pilot_fixed
#print axioms spatial_value
#print axioms force_value
#print axioms wave_force
#print axioms wave_dynamics
#print axioms wave_matter_trivial
end ADM.Quantum.NormalField
