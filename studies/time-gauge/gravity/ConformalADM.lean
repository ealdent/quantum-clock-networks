import ConformalLocal

/-! # Unit-lapse ADM potentials and the traced force

At fixed scalar field the scalar gradient energy is homogeneous
under arbitrary local conformal variations. The two tests therefore
extract the negative of their pure curvature values on the whole
zero-momentum ADM density.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


theorem NoGrad.add {a b : L} (ha : NoGrad a) (hb : NoGrad b) : NoGrad (a+b) := by
  intro f
  rw [map_add,map_add,ha f,hb f,mul_add]

theorem NoGrad.mul {a b : L} (ha : NoGrad a) (hb : NoGrad b) : NoGrad (a*b) := by
  intro f
  rw [Z_mul,Z_mul 1,ha f,hb f]
  ring

theorem noGrad_v : NoGrad metric.v := by
  intro f
  rw [Z_v,Z_v]
  ring

theorem noGrad_const (r : ℝ) : NoGrad (constR L r) := by
  intro f
  rw [Z_const,Z_const,mul_zero]

theorem noGrad_interaction (u : Interaction) : NoGrad u.val := by
  intro f
  rw [Z_interaction,Z_interaction,mul_zero]

theorem noGrad_gradient (u : Interaction) : NoGrad (metric.normGrad u.localState.rest) := by
  intro f
  simp only [Metric.normGrad,Interaction.localState,State.rest,pair,outer,grad,
    map_sum,Z_mul,Z_b,Z_space,Z_scalar,map_zero,mul_zero,zero_mul,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem energy_split (u : Interaction) (Λ : ℝ) :
    energyDensity u Λ + curvature =
      metric.v * (constR L (2*Λ) + u.val) +
        half L * (metric.v * metric.normGrad u.localState.rest) := by
  simp only [energyDensity,curvature,Metric.energy,Metric.kinetic,Metric.tau,State.rest,
    Interaction.localState,zero_pair,pair_zero,minimal,constR,map_mul,map_ofNat,map_one]
  ring

theorem noGrad_energy (u : Interaction) (Λ : ℝ) :
    NoGrad (energyDensity u Λ + curvature) := by
  rw [energy_split]
  exact (noGrad_v.mul ((noGrad_const _).add (noGrad_interaction u))).add
    ((noGrad_const _).mul (noGrad_v.mul (noGrad_gradient u)))

theorem polar_add (f h a b : L) : polar f h (a+b) = polar f h a + polar f h b := by
  simp only [polar,map_add]
  ring

theorem polar_sub (f h a b : L) : polar f h (a-b) = polar f h a - polar f h b := by
  simp only [polar,Z_sub]
  ring

private theorem recover_neg {A : Type} [CommRing A] {x y : A} (he : x+y=0) : x = -y :=
  eq_neg_of_add_eq_zero_left he

theorem polar_energy (u : Interaction) (Λ : ℝ) (f h : L) :
    polar f h (energyDensity u Λ) = -(4 * region.space.dir (flux f) h) := by
  have he := (noGrad_energy u Λ).polar_zero f h
  rw [polar_add,polar_curvature] at he
  exact recover_neg (A := L) he

theorem extract_energy (u : Interaction) (Λ : ℝ) :
    extract (energyDensity u Λ) = -(4 * gradient) := by
  rw [extract_eq,polar_energy,gradient]

theorem mix_energy (u : Interaction) (Λ : ℝ) :
    mix (energyDensity u Λ) = -(4 * cross) := by
  rw [mix_eq,polar_energy,cross]

theorem polar_force (f h : L) {a : L} (ha : NoGrad a) :
    polar f h (a - 2 * curvature) = -(8 * region.space.dir (flux f) h) := by
  rw [two_mul,polar_sub,ha.polar_zero,polar_add,polar_curvature]
  ring

theorem extract_force {a : L} (ha : Ultralocal a) :
    extract (a - 2 * curvature) = -(8 * gradient) := by
  rw [extract_eq,polar_force _ _ (noGrad_of_ultralocal ha),gradient]

theorem mix_force {a : L} (ha : Ultralocal a) :
    mix (a - 2 * curvature) = -(8 * cross) := by
  rw [mix_eq,polar_force _ _ (noGrad_of_ultralocal ha),cross]

#print axioms noGrad_gradient
#print axioms energy_split
#print axioms noGrad_energy
#print axioms polar_energy
#print axioms extract_energy
#print axioms mix_energy
#print axioms polar_force
#print axioms extract_force
#print axioms mix_force
end ADM.Quantum.Conformal
