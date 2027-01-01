import OrderScalar
import OrderSpatial
import ScalarFrame

/-! # Families of polynomial waves with a common finite set of relative grades -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
abbrev E := ℕ → Wave
abbrev End := Module.End ℂ E
abbrev Output := ℕ → Values

def view : E →ₗ[ℂ] Output where
  toFun v j := forget (v j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem faithful : Function.Injective view :=
  fun _ _ h => funext fun j => forget_inj (congrFun h j)

def act (A : Op) : End where
  toFun v j := A (v j)
  map_add' p q := funext fun j => map_add A (p j) (q j)
  map_smul' c p := funext fun j => map_smul A c (p j)

theorem act_at (A : Op) (p : E) (j : ℕ) : act A p j = A (p j) := rfl

def amp (i : ℤ) (t : ℝ) := character (-1/3) i t

theorem amp_cancel (i : ℤ) (t : ℝ) : amp (-i) t * amp i t = 1 := by
  rw [amp,amp,←char_add,neg_add_cancel,char_const]

def sweep (δ : ℕ → ℤ) (t : ℝ) : End where
  toFun p j := amp (-δ j) t • pre t (p j)
  map_add' p q := by funext j; simp only [Pi.add_apply,map_add,smul_add]
  map_smul' c p := by funext j; simp only [Pi.smul_apply,map_smul,RingHom.id_apply]; rw [smul_comm]

theorem sweep_at (δ : ℕ → ℤ) (t : ℝ) (p : E) (j : ℕ) :
    sweep δ t p j = amp (-δ j) t • pre t (p j) := rfl

theorem sweep_flow (δ : ℕ → ℤ) : Projection.Flow (sweep δ) (-1/3) where
  unit := by
    apply LinearMap.ext
    intro p
    funext j
    rw [sweep_at,amp,char_origin,pre_flow.unit,one_smul]
    rfl
  add s t := by
    apply LinearMap.ext
    intro p
    funext j
    rw [Module.End.mul_apply,sweep_at,sweep_at,sweep_at,map_smul,smul_smul,amp,amp,amp,
      char_translation,pre_flow.add,Module.End.mul_apply]
  nonzero := by norm_num

def spin (s : ℝ) : End := act (rho s)

theorem spin_flow : Projection.Flow spin 1 where
  unit := by
    apply LinearMap.ext
    intro p
    funext j
    rw [spin,act_at,rho_zero]
    rfl
  add s t := by
    apply LinearMap.ext
    intro p
    funext j
    rw [spin,act_at,rho_add]
    rfl
  nonzero := one_ne_zero

variable {δ : ℕ → ℤ} {n l : ℤ} {v : E}

theorem sweep_iff : Projection.Eigen (sweep δ) (-1/3) n v ↔
    ∀ j, Eigen pre (-1/3) (δ j+n) (v j) := by
  constructor
  · intro e j t
    have b := congrFun (e t) j
    rw [sweep_at,Pi.smul_apply] at b
    rw [char_add,←smul_smul,←b,smul_smul,amp,←char_add,add_neg_cancel,char_const,one_smul]
  · intro e t
    funext j
    rw [sweep_at,e j t,Pi.smul_apply,amp,smul_smul,←char_add,←add_assoc,neg_add_cancel,zero_add]

theorem spin_iff : Projection.Eigen spin 1 l v ↔ ∀ j, Eigen rho 1 l (v j) :=
  ⟨fun h j s => congrFun (h s) j,fun h s => funext fun j => h j s⟩

#print axioms sweep_flow
#print axioms spin_flow
#print axioms sweep_iff
#print axioms spin_iff
end Family
end Order

end ADM.Quantum.Response
