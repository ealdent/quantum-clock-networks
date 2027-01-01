import HalfFock

/-!
# Algebraic solutions on the half-density cylinder polynomials

The zero-coordinate character solves both sets of constraints. The
normal equations already determine every algebraic solution up to scale.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 820000

def origin : P →ₗ[ℂ] ℂ where
  toFun p := p.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem origin_apply (p : P) : origin p = p.val 0 := rfl
theorem origin_one : origin 1 = 1 := rfl
theorem origin_mul (p q : P) : origin (p*q) = origin p * origin q := rfl
theorem origin_adj (p : P) : origin (adj p) = conj (origin p) := rfl
theorem origin_field (f : R) : origin (field f) = 0 := B_zero f

theorem origin_normal (f : R) (p : P) : origin (field f * p) = 0 := by
  rw [origin_mul,origin_field,zero_mul]

theorem origin_D (X : Vec R) (p : P) : origin (D X p) = 0 := by
  induction p using polys_induction with
  | constant z => rw [D_lit,map_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,zero_add]
  | step f p _ =>
    rw [D_mul,D_field,smul_mul_assoc,map_add,map_smul,origin_normal,
      origin_normal,smul_zero,zero_add]

theorem origin_square (p : P) : origin (adj p * p) = ((‖origin p‖^2:ℝ):ℂ) :=
  square_val p 0

def NormalSolution (L : P →ₗ[ℂ] ℂ) : Prop := ∀ f p, L (field f * p) = 0

def JointSolution (L : P →ₗ[ℂ] ℂ) : Prop :=
  NormalSolution L ∧ ∀ X p, L (D X p) = 0

theorem origin_joint : JointSolution origin := ⟨origin_normal,origin_D⟩

theorem solution_eq {L : P →ₗ[ℂ] ℂ} (h : NormalSolution L) : L = L 1 • origin := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.smul_apply,smul_eq_mul]
  induction p using polys_induction with
  | constant z =>
    have e : lit z = z • (1:P) := (mul_one _).symm.trans (lit_mul z 1)
    rw [e,map_smul,map_smul,origin_one,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]
  | add p q ih ik => rw [map_add,map_add,ih,ik,mul_add]
  | step f p _ => rw [h,origin_normal,mul_zero]

theorem joint_iff (L : P →ₗ[ℂ] ℂ) : JointSolution L ↔ ∃ c : ℂ, L = c • origin := by
  refine ⟨fun h => ⟨_,solution_eq h.1⟩,?_⟩
  rintro ⟨c,rfl⟩
  constructor
  · intro f p
    rw [LinearMap.smul_apply,origin_normal,smul_zero]
  · intro X p
    rw [LinearMap.smul_apply,origin_D,smul_zero]

theorem normalized_unique {L : P →ₗ[ℂ] ℂ} (h : NormalSolution L) (hn : L 1 = 1) :
    L = origin := by
  simpa only [hn,one_smul] using solution_eq h

#print axioms origin_normal
#print axioms origin_D
#print axioms origin_joint
#print axioms origin_square
#print axioms solution_eq
#print axioms joint_iff
#print axioms normalized_unique
end ADM.Quantum.HalfFock
