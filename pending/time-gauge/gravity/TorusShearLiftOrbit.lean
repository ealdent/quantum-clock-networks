import TorusShearLiftAtlas

/-! # Comparison on translated representatives of exact marked vacuum data -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open Filter
open scoped Topology
open TorusAtlas (Atlas Ball shearUnit)
open LatticeChart (shifted shifted_add shifted_scale)
namespace Slice

variable {s c : ℝ}

/-- The metric is read at fixed scale on exact Einstein initial data. -/
def data (u : Atlas s c) (r : ℝ) := {d : TorusAtlas.State //
  Ball s u.t d ∧ d.1 = r ∧ LatticeExact.Vacuum c (u.z d) (u.W d)}

variable {u : Atlas s c} {r : ℝ}

def pull (u : Atlas s c) (r : ℝ) : Wave →ₗ[ℂ] (data u r → ℂ) where
  toFun ψ d := ψ.val (u.z d.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Matches (f g : data u r → ℂ) : Prop :=
  ∀ d e : data u r, ∀ v : Point, shifted v (u.q d.val) = u.q e.val → f d = g e

theorem Matches.eq {f g : data u r → ℂ} (h : Matches f g) : f = g := by
  funext d
  apply h d d 0
  funext i j
  apply eval_ext
  intro x
  simp only [shifted,eval_translate,add_zero]

def Preserves (u : Atlas s c) (r : ℝ) (T : Op Wave) : Prop :=
  ∀ ψ φ, Matches (pull u r ψ) (pull u r φ) → Matches (pull u r (T ψ)) (pull u r (T φ))

theorem orbit {d e : data u r} (v : Point) (h : shifted v (u.q d.val) = u.q e.val)
    (i : Fin 5) :
    ∀ᶠ t in 𝓝 (0:ℝ), shifted v (u.q (TorusAtlas.line d.val (shearUnit i) 0 t)) =
        u.q (TorusAtlas.line e.val (shearUnit i) 0 t) := by
  filter_upwards [TorusAtlas.metric_line u d.property.1 (shearUnit i) 0,
    TorusAtlas.metric_line u e.property.1 (shearUnit i) 0] with t hd he
  rw [hd,he,shifted_add,shifted_scale,shifted_scale,h,d.property.2.1,e.property.2.1,
    TorusAtlas.Project.frame_shear,TorusModuli.basis,TorusAtlas.Homogeneous.uniform_shift]

theorem pull_deriv (d : data u r) (i : Fin 5) (ψ : Wave) (V : Interaction) (Λ : ℝ) :
    HasDerivAt (fun t => ψ.val (u.z (TorusAtlas.line d.val (shearUnit i) 0 t)))
      (Complex.I * pull u r (shapeP (normalOp V Λ) detOp positions r i ψ) d) 0 := by
  have e := shear_deriv u d.property.1 i ψ V Λ
  rw [d.property.2.1] at e
  exact e

theorem preservesP (u : Atlas s c) (r : ℝ) (i : Fin 5) (V : Interaction) (Λ : ℝ) :
    Preserves u r (shapeP (normalOp V Λ) detOp positions r i) := by
  intro ψ φ h d e v hv
  apply mul_left_cancel₀ Complex.I_ne_zero
  apply (pull_deriv d i ψ V Λ).unique
  apply (pull_deriv e i φ V Λ).congr_of_eventuallyEq
  filter_upwards [shear_vacuum u d.property.1 i,shear_vacuum u e.property.1 i,
    orbit v hv i] with t hd he ht
  exact h ⟨_,hd.1,hd.2.1.trans d.property.2.1,hd.2.2.mpr d.property.2.2⟩
    ⟨_,he.1,he.2.1.trans e.property.2.1,he.2.2.mpr e.property.2.2⟩ v ht

theorem pull_read (d : data u r) (i : Fin 5) (ψ : Wave) :
    pull u r (shapeQ positions r i ψ) d = (d.val.2.1.1 i:ℂ) * pull u r ψ d := by
  have e := shear_read u d.property.1 i ψ
  rw [d.property.2.1] at e
  exact e

theorem preservesQ (u : Atlas s c) (r : ℝ) (i : Fin 5) :
    Preserves u r (shapeQ positions r i) := by
  intro ψ φ h d e v hv
  have g := TorusAtlas.Homogeneous.reading_shift i v (u.q d.val)
  rw [hv,TorusAtlas.Homogeneous.reading_exact e.property.1,
    TorusAtlas.Homogeneous.reading_exact d.property.1] at g
  rw [pull_read,pull_read,g,h d e v hv]

#print axioms Matches.eq
#print axioms orbit
#print axioms preservesP
#print axioms preservesQ
end Slice

end ADM.Quantum.ShearLift
