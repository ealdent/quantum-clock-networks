import ScalarWardDomain

/-! # Symmetric raising and lowering edges on the smooth common domain -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 640000

def bottom (x : V) := (parts x).1
def upper (x : V) := (parts x).2.1
def lower (x : V) := (parts x).2.2.1
def roof (x : V) := (parts x).2.2.2

def blend (x : V) := upper x + lower x
theorem blend_add (x y : V) : blend (x+y) = blend x + blend y := by
  simp only [blend,upper,lower,map_add,Prod.fst_add,Prod.snd_add]
  exact add_add_add_comm _ _ _ _
theorem blend_smul (a : ℝ) (x : V) : blend (a • x) = a • blend x := by
  simp only [blend,upper,lower,map_smul,Prod.smul_fst,Prod.smul_snd,smul_add]
theorem neg_add' (x y : Drift) : -(x+y) = -x + -y := by abel

def start (f : R) (x : V) :=
  mk (avg (f * (upper x).1)) (bottom x • f, 0, 0) 0 0
def first (f : R) (x : V) :=
  let s := dotMap (grad f) (upper x).2.1
  let z := (blend x).1 • grad f
  mk 0 (s,z,0) (s,0,0) 0
def second (f : R) (x : V) :=
  let u := -crossMap (grad f) (upper x).2.2
  let v := crossMap (grad f) (blend x).2.1
  mk 0 (0,u,v) (0,u,0) 0
def finish (f : R) (x : V) :=
  let z := roof x • grad f
  mk 0 (0,0,z) (0,0,z) (avg (dotMap (grad f) (blend x).2.2))

def b₀ : R →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.mk₂ ℝ start
    (by intros; apply parts.injective; simp [start,add_mul,smul_add])
    (by intros; apply parts.injective; simp [start,smul_smul,mul_comm])
    (by intros; apply parts.injective; simp [start,bottom,upper,mul_add,add_smul])
    (by intros; apply parts.injective; simp [start,bottom,upper,mul_smul])

def b₁ : R →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.mk₂ ℝ first
    (by intros; apply parts.injective; simp [first,smul_add])
    (by intros; apply parts.injective; simp [first]; exact smul_comm _ _ _)
    (by intros; apply parts.injective; simp [first,upper,blend_add,add_smul])
    (by intros; apply parts.injective; simp [first,upper,blend_smul,smul_assoc])

def b₂ : R →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.mk₂ ℝ second
    (by intros; apply parts.injective; simp [second]; exact add_comm _ _)
    (by intros; apply parts.injective; simp [second])
    (by intros; apply parts.injective; simp [second,upper,blend_add]; exact add_comm _ _)
    (by intros; apply parts.injective; simp [second,upper,blend_smul])

def b₃ : R →ₗ[ℝ] Module.End ℝ V :=
  LinearMap.mk₂ ℝ finish
    (by intros; apply parts.injective; simp [finish,smul_add])
    (by intros; apply parts.injective; simp [finish,smul_smul,mul_comm])
    (by intros; apply parts.injective; simp [finish,roof,blend_add,add_smul])
    (by intros; apply parts.injective; simp [finish,roof,blend_smul,mul_smul])

theorem b₀_apply (f : R) (x : V) : b₀ f x = start f x := rfl
theorem b₁_apply (f : R) (x : V) : b₁ f x = first f x := rfl
theorem b₂_apply (f : R) (x : V) : b₂ f x = second f x := rfl
theorem b₃_apply (f : R) (x : V) : b₃ f x = finish f x := rfl

#print axioms b₀_apply
#print axioms b₁_apply
#print axioms b₂_apply
#print axioms b₃_apply
end ADM.Quantum.ScalarWard.Four
