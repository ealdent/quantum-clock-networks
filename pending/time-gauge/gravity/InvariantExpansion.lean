import InvariantDrift
import InvariantRate

/-! # Multiply the scalar oscillations by any background wave

The correction is independent of the lapse. Its exact mixed Hessian
has one term of order n². Both first commutators involve the fixed
background, and so each costs at most one power of n. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 220000

variable (u : Interaction) (Λ : ℝ) (N : R) (a : L) (n : ℕ) (p : Wave)

def liftPair := mult (a * energyDensity u Λ) (mult (metric.v * a) p)

def insertPair := liftPair u Λ (cosine n).val p + liftPair u Λ (sine n).val p

def perturb := (eps n:ℂ)^2 • (insertPair u Λ n p - insertPair u Λ 0 p)

theorem insert_spatial (hp : p ∈ spatialKernel) :
    insertPair u Λ n p ∈ spatialKernel :=
  spatialKernel.add_mem (weighted_preserves (cosine n) u Λ hp)
    (weighted_preserves (sine n) u Λ hp)

theorem perturb_spatial (hp : p ∈ spatialKernel) :
    perturb u Λ n p ∈ spatialKernel :=
  spatialKernel.smul_mem _ (spatialKernel.sub_mem
    (insert_spatial u Λ n p hp) (insert_spatial u Λ 0 p hp))

theorem perturb_structure (hp : p ∈ spatialKernel) (M : R) :
    S N M (perturb u Λ n p) = 0 :=
  spatial_structure (perturb_spatial u Λ n p hp) N M

theorem perturb_seed : perturb u Λ n seed = (eps n:ℂ)^2 • defect u Λ n := by
  simp only [perturb,insertPair,liftPair,mult_seed,defect,pairWave,weightedWave,cosine,sine]

theorem norm_frequency (hn : n ≠ 0) : (eps n:ℂ)^2 * (-(n:ℂ)^2) = -1 := by
  rw [eps,Complex.ofReal_inv,Complex.ofReal_natCast,inv_pow,mul_neg,
    inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn))]

theorem perturb_seed_kinetic (hn : n ≠ 0) :
    gravK N (perturb u Λ n seed) = -atom (normal u Λ N).U := by
  rw [perturb_seed,map_smul,defect_kinetic,smul_smul,norm_frequency _ hn,neg_one_smul]

def rest :=
  mult (metric.v * a) (br (gravK N) (mult (a * energyDensity u Λ)) p) +
  mult (a * energyDensity u Λ) (br (gravK N) (mult (metric.v * a)) p) +
  liftPair u Λ a (gravK N p)

theorem lift_expansion (z : Q) :
    (gravK N (liftPair u Λ a p)).val z =
      (gravK N (weightedWave u Λ a)).val z * p.val z + (rest u Λ N a p).val z := by
  let X := a * energyDensity u Λ
  let Y := metric.v * a
  have h := LinearMap.congr_fun (gravK_double N X Y) p
  have g := gravK_mul_atom N X Y
  rw [br_apply,LinearMap.smul_apply] at h
  rw [br_apply,gravK_atom,map_zero,sub_zero] at g
  have h' : gravK N (mult X (mult Y p)) =
      (-2:ℂ) • mult ((normal (Interaction.const 0) 0 N).N X Y) p +
      mult Y (br (gravK N) (mult X) p) +
      mult X (br (gravK N) (mult Y) p) + mult X (mult Y (gravK N p)) := by
    rw [← h,sub_add_cancel,br_apply,br_apply,map_sub,add_assoc,sub_add_cancel,sub_add_cancel]
  change (gravK N (mult X (mult Y p))).val z = (gravK N (mult X (atom Y))).val z * p.val z + _
  rw [h',g]
  simp only [rest,liftPair,X,Y,Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,mult_apply,atom_apply]
  ring

def leftover := rest u Λ N (cosine n).val p + rest u Λ N (sine n).val p

def remainder := (eps n:ℂ)^2 • (leftover u Λ N n p - leftover u Λ N 0 p)

theorem insert_expansion (z : Q) :
    (gravK N (insertPair u Λ n p)).val z =
      (gravK N (pairWave u Λ n)).val z * p.val z + (leftover u Λ N n p).val z := by
  simp only [insertPair,map_add,Submodule.coe_add,Pi.add_apply,lift_expansion,pairWave,
    leftover,cosine,sine]
  ring

theorem perturb_kinetic (hn : n ≠ 0) :
    gravK N (perturb u Λ n p) =
      -mult (normal u Λ N).U p + remainder u Λ N n p := by
  apply Subtype.ext
  funext z
  have h := congrArg (fun r : Wave => r.val z) (perturb_seed_kinetic u Λ N n hn)
  simp only [perturb_seed,defect,map_smul,map_sub,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_neg,Pi.neg_apply,
    atom_apply] at h
  simp only [perturb,map_smul,map_sub,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    Submodule.coe_sub,Pi.sub_apply,insert_expansion,Submodule.coe_add,Pi.add_apply,
    Submodule.coe_neg,Pi.neg_apply,mult_apply,remainder]
  linear_combination h * p.val z

#print axioms perturb_spatial
#print axioms perturb_structure
#print axioms perturb_seed_kinetic
#print axioms lift_expansion
#print axioms perturb_kinetic
end ADM.Quantum.Invariant
