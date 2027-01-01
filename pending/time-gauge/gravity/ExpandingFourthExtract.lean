import ExpandingFourthOptimal

/-! # Scalar force as a quadratic expression in one normal

Only the unit coordinate lapse is used. The map choosing a linear extension
to all operators has no continuity assumption. On the normals considered
below its restriction is forced by its pointwise evaluation formula.
-/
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

def translateScalar : Op := Complex.I • Calculus.D (NormalField.slide 1)

theorem translate_mult (a : L) :
    br translateScalar (mult a) = mult ((NormalField.slide 1).S a) := by
  rw [translateScalar,left_smul,HJ.Oscillation.shift_mult,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul]

/-- A scalar test chosen independently of the differentiated argument. -/
def testAt (z : Q) := mult (NormalField.fieldTest (sigma z ^ 3))

def extraction (A : Op) (p : Wave) (z : Q) : ℂ :=
  -((br A (testAt z) seed).val z) * p.val z

private def view : Op →ₗ[ℂ] (Wave → Q → ℂ) where
  toFun A p z := (A p).val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rawExtract : Op →ₗ[ℂ] (Wave → Q → ℂ) where
  toFun := extraction
  map_add' A B := by
    funext p z
    simp only [extraction,left_add,LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,
      neg_add,add_mul]
  map_smul' k A := by
    funext p z
    simp only [extraction,left_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem lift_extraction :
    ∃ T : Op →ₗ[ℂ] Op, ∀ A B : Op, (∀ p z, extraction A p z = (B p).val z) → T A = B := by
  have hv : Function.Injective view := fun _ _ h =>
    LinearMap.ext fun p => Subtype.ext (funext (fun z => congrFun (congrFun h p) z))
  obtain ⟨j,hj⟩ := LinearMap.exists_leftInverse_of_injective
    (K := ℂ) (V := Op) (V' := Wave → Q → ℂ) view (LinearMap.ker_eq_bot.mpr hv)
  refine ⟨j.comp rawExtract,fun A B h => ?_⟩
  have h' : rawExtract A = view B := funext (fun p => funext (h p))
  rw [LinearMap.comp_apply,h']
  exact LinearMap.congr_fun hj B

def projectScalar : Op →ₗ[ℂ] Op := Classical.choose lift_extraction

theorem project_of_read {A B : Op} (h : ∀ p z, extraction A p z = (B p).val z) :
    projectScalar A = B := Classical.choose_spec lift_extraction _ _ h

theorem project_of_zero {A : Op} (h : ∀ z, (br A (testAt z) seed).val z = 0) :
    projectScalar A = 0 := by
  apply project_of_read
  intro p z
  rw [extraction,h,neg_zero,zero_mul]
  rfl

def scalarForce (A : Op) : Op := br (translateScalar + projectScalar A) A

theorem force_tracks {δ : ℝ} {G : ℝ → Op} {B : Op} (hd : 0 ≤ δ) (h : Tracks δ G B) :
    Tracks δ (fun t => scalarForce (G t)) (scalarForce B) := by
  have aux {g : ℝ → Op} (hs : Series δ g) : Series δ (fun t => projectScalar (g t)) := by
    induction hs with
    | term A d h =>
      simp only [map_smul]
      exact .term _ _ h
    | zero => simp only [map_zero]; exact .zero
    | add _ _ ih ik =>
      simp only [map_add]
      exact ih.add ik
  have k : Tracks δ (fun t => projectScalar (G t)) (projectScalar B) := by
    unfold Tracks
    have q := aux h
    have e (A B : Op) : projectScalar (A-B) = projectScalar A - projectScalar B :=
      map_sub projectScalar A B
    simpa only [e] using q
  exact ((Tracks.const δ translateScalar).add k).bracket h hd

#print axioms lift_extraction
#print axioms project_of_read
#print axioms force_tracks

end ADM.Quantum.Response.Fourth
