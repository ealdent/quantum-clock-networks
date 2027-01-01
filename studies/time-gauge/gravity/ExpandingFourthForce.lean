import ExpandingFourthTranslate

/-! # Recovering the undressed scalar force after any finite list of common tilts -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

/-- Conditions carried by a single normal operator and its scalar translation. -/
structure ForceLaw (A F : Op) : Prop where
  second : Twice A
  derivative : ∀ a : L, projectScalar (br A (mult a)) = br translateScalar (mult a)
  commutes : ∀ a : L, br (projectScalar A) (mult a) = 0
  force : scalarForce A = F
  fixed : ∀ a : L, br F (mult a) = 0

variable {A F : Op}

theorem projection_second (h : Twice A) (a b : L) :
    projectScalar (br (br A (mult a)) (mult b)) = 0 := by
  apply project_of_zero
  intro z
  rw [testAt,h a b,LinearMap.zero_apply]
  rfl

theorem ForceLaw.project (h : ForceLaw A F) (k : ℂ) (a : L) :
    projectScalar (tilt k a A) = projectScalar A + k • br translateScalar (mult a) := by
  rw [tilt,map_add,map_add,map_smul,map_smul,h.derivative,projection_second h.second,
    smul_zero,add_zero]

theorem ForceLaw.transport (h : ForceLaw A F) (k : ℂ) (a : L) :
    translateScalar + projectScalar (tilt k a A) =
      tilt k a (translateScalar + projectScalar A) := by
  rw [h.project,tilt,left_add,h.commutes,add_zero,translate_mult,br_mult,smul_zero,add_zero,
    add_assoc]

theorem ForceLaw.tilted (h : ForceLaw A F) (k : ℂ) (a : L) : ForceLaw (tilt k a A) F := by
  refine ⟨h.second.tilted k a,?_,?_,?_,h.fixed⟩
  · intro b
    rw [tilt,left_add,left_add,left_smul,left_smul,h.second a a b,smul_zero,add_zero,
      map_add,map_smul,projection_second h.second,smul_zero,add_zero,h.derivative]
  · intro b
    rw [h.project,left_add,h.commutes,left_smul,translate_mult,br_mult,smul_zero,zero_add]
  · have hv : Twice (translateScalar + projectScalar A) := by
      intro x y z
      rw [left_add,h.commutes,add_zero,translate_mult,br_mult,left_zero]
    have hg : br (translateScalar + projectScalar A) A = F := h.force
    rw [scalarForce,h.transport,tilt_br _ _ _ _ hv h.second,hg]
    rw [hg,h.fixed]

def inputForce (t κ b d : ℝ) : Op :=
  br translateScalar (mass κ 1) +
  ex (-t) • br translateScalar (cubic b 1) +
  ex (-4/3*t) • br translateScalar (mult (gradTerm 1)) +
  ex (-2*t) • br translateScalar (fourth d 1)

variable {u : Interaction} {κ b d : ℝ}

theorem force_scaled (h : Model u κ b d) (t Λ : ℝ) :
    ForceLaw (scaled t u Λ 1) (inputForce t κ b d) := by
  refine ⟨Antisym.scaled_twice t u Λ 1,projected_scaled_br h t Λ,?_,?_,?_⟩
  · intro a
    rw [projected_scaled h,left_zero]
  · rw [scalarForce,projected_scaled h,add_zero,normal_eq h,core,remnant]
    simp only [inputForce,right_add,right_smul,translate_kinetic,translate_gravity,
      translate_curve,translate_source,smul_zero,zero_add]
  · intro a
    simp only [inputForce,mass,cubic,fourth,coeffOp,right_smul,translate_mult,
      left_add,left_smul,br_mult,smul_zero,add_zero]

theorem force_stack (h : Model u κ b d) (t Λ : ℝ) (ps : List (ℂ × L)) :
    ForceLaw (stack (scaled t u Λ) ps 1) (inputForce t κ b d) := by
  induction ps with
  | nil => exact force_scaled h t Λ
  | cons p ps ih =>
    obtain ⟨k,a⟩ := p
    exact ih.tilted k a

#print axioms ForceLaw.tilted
#print axioms force_scaled
#print axioms force_stack

end ADM.Quantum.Response.Fourth
