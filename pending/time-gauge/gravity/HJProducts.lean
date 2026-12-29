import HJWaves

/-! # Product and commutator identities on the whole wave domain

The second commutator is computed on arbitrary complex polynomials.
No constraint or collinearity assumption is imposed on the two local
density labels. In particular the third commutator vanishes identically.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 780000

variable (N : R) (X : Vec R) (a b d : L)

theorem br_mult : br (mult a) (mult b) = 0 := sub_eq_zero.mpr (mult_comm a b)

theorem mult_wave (p q : Poly L) :
    mult a (Domain.wave region.calculus.value p q) =
      Domain.wave region.calculus.value (.mul (.atom a) p) (.mul (.atom a) q) :=
  Positivity.mult_wave _ _ _ _

theorem gravK_mul : br (gravK N) (mult a) seed = 0 :=
  Positivity.comm_unit region.locality _ _

theorem gravK_mul_wave (p q : Poly L) (z : Q) :
    (br (gravK N) (mult a) (Domain.wave region.calculus.value p q)).val z =
      -2 * Domain.amp region.calculus.value
        (Poly.gamma (normal (Interaction.const 0) 0 N).N (.atom a) p)
        (Poly.gamma (normal (Interaction.const 0) 0 N).N (.atom a) q) z :=
  Positivity.comm_wave region.locality (region.normal (kernel N) 0) a p q z

theorem gravK_double :
    br (br (gravK N) (mult a)) (mult b) =
      (-2:ℂ) • mult ((normal (Interaction.const 0) 0 N).N a b) := by
  apply LinearMap.ext
  intro ψ
  obtain ⟨p,q,rfl⟩ := Domain.cases _ ψ
  apply Subtype.ext
  funext z
  rw [br_apply, mult_wave, LinearMap.smul_apply]
  change (br (gravK N) (mult a) _).val z - (mult b (br (gravK N) (mult a) _)).val z =
    (-2:ℂ) * (mult _ _).val z
  rw [gravK_mul_wave, mult_apply, gravK_mul_wave, mult_apply]
  simp [Domain.wave, Domain.amp]
  ring

theorem gravK_mul_atom :
    br (gravK N) (mult a) (atom b) =
      (-2:ℂ) • atom ((normal (Interaction.const 0) 0 N).N a b) := by
  have h := LinearMap.congr_fun (gravK_double N a b) seed
  rw [br_apply, mult_seed, gravK_mul, map_zero, sub_zero, LinearMap.smul_apply, mult_seed] at h
  exact h

theorem gravK_third : br (br (br (gravK N) (mult a)) (mult b)) (mult d) = 0 := by
  rw [gravK_double, br, smul_mul_assoc, mul_smul_comm, mult_comm]
  exact sub_self ((-2:ℂ) • (mult d * mult ((normal (Interaction.const 0) 0 N).N a b)))

theorem D_mul : br (D X) (mult a) = -Complex.I • mult ((tangent X).S a) := by
  apply LinearMap.ext
  intro ψ
  obtain ⟨p,q,rfl⟩ := Domain.cases _ ψ
  apply Subtype.ext
  funext z
  rw [br_apply, mult_wave, LinearMap.smul_apply, D, Calculus.D_wave, Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z - (mult a _).val z =
    -Complex.I * (mult _ _).val z
  rw [mult_apply, mult_apply]
  simp [Domain.wave, Domain.amp]
  ring

theorem D_atom : D X (atom a) = -Complex.I • atom ((tangent X).S a) := by
  have h := LinearMap.congr_fun (D_mul X a) seed
  rw [br_apply, mult_seed, D_seed, map_zero, sub_zero, LinearMap.smul_apply, mult_seed] at h
  exact h

#print axioms br_mult
#print axioms gravK_mul
#print axioms gravK_double
#print axioms gravK_mul_atom
#print axioms gravK_third
#print axioms D_mul
#print axioms D_atom
end ADM.Quantum.HJ
