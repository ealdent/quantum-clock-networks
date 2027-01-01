import SplitJointPolarize

/-! # Gaussian pairing formula for the lapse covariance -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (Frequency side)
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

/-- The limiting two-point function of the normalized gravitational normals. -/
def lapseCov (f g : R) : ℂ := (V : ℂ) * (avg (f*g) : ℂ)

theorem lapseCov_self (f : R) : lapseCov f f = (variance f : ℂ) := by
  rw [lapseCov,variance,Complex.ofReal_mul]

theorem lapseCov_symm (f g : R) : lapseCov f g = lapseCov g f := by
  rw [lapseCov,lapseCov,mul_comm f g]

theorem lapseCov_add (f g r : R) : lapseCov (f+g) r = lapseCov f r + lapseCov g r := by
  rw [lapseCov,lapseCov,lapseCov,add_mul,map_add,Complex.ofReal_add,mul_add]

/-- The zero field and negative covariance make the Wick recursion add
positive pair contributions, with no unpaired field term. -/
private def gaussianFamily : Family R ℂ where
  φ := fun _ => 0
  C := fun f g => -lapseCov f g
  ccr f g := by rw [lapseCov_symm f g]; simp

/-- Sum over all pairings, with each pair weighted by the lapse covariance. -/
def joint (l : List R) : ℂ := gaussianFamily.W l

@[simp] theorem joint_nil : joint [] = 1 := rfl

/-- Pair the head with one slot in the tail, retaining multiplicity even if
several of the entries coincide. -/
theorem joint_cons (f : R) (l : List R) :
    joint (f::l) = slots l (fun g r => lapseCov f g * joint r) := by
  rw [joint,Family.W_cons,SplitWick.contract]
  change 0 * joint l - slots l (fun g r => -lapseCov f g • joint r) = _
  rw [zero_mul,zero_sub,←neg_one_mul,←slots_mul_left]
  apply slots_congr
  intro a r _
  simp [smul_eq_mul]

@[simp] theorem joint_one (f : R) : joint [f] = 0 := by rw [joint_cons,slots_nil]

@[simp] theorem joint_two (f g : R) : joint [f,g] = lapseCov f g := by
  rw [joint_cons,slots_cons,slots_nil,joint_nil,mul_one,add_zero]

theorem joint_perm {l m : List R} (h : l.Perm m) : joint l = joint m :=
  gaussianFamily.W_perm h

theorem joint_symmetric : SymmetricAdditive joint where
  perm := joint_perm
  add f g l := by simp only [joint_cons,lapseCov_add,add_mul,slots_add]

private theorem slots_repeat (k : ℕ) (a : R) (G : R → List R → ℂ) :
    slots (List.replicate (k+1) a) G = ((k:ℂ) + 1) * G a (List.replicate k a) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,slots_cons,ih,←List.replicate_succ,Nat.cast_succ]
    ring

/-- On repeated arguments the pairing prescription agrees with the
single-lapse moment polynomial at every order. -/
theorem joint_diagonal (f : R) (k : ℕ) :
    joint (List.replicate k f) = IID.gaussian (variance f : ℂ) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => exact joint_one f
  | more n ih _ =>
    rw [List.replicate_succ,joint_cons,slots_repeat,lapseCov_self,ih,IID.gaussian,mul_assoc]

#print axioms lapseCov
#print axioms lapseCov_self
#print axioms lapseCov_symm
#print axioms lapseCov_add
#print axioms joint
#print axioms joint_nil
#print axioms joint_cons
#print axioms joint_one
#print axioms joint_two
#print axioms joint_perm
#print axioms joint_symmetric
#print axioms joint_diagonal
end ADM.Split.Moment
