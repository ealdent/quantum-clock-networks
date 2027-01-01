import SliceEinsteinFrame

/-! # The raised spatial index in the bracket is the atlas metric inverse -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

namespace Einstein
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (RegularAt axisTime)
open TorusSpace (eval)
variable {s c ε t : ℝ} {u : Atlas s c} {b : Gauge u} {γ : ℝ → Quantum.TorusAtlas.State}

open Quantum (atPoint g)

/-- Coordinate components of an abstract spatial covector. -/
def components (l : Cov) : X := fun i => l (Pi.single i 1)

theorem components_apply (l : Cov) (v : X) : components l ⬝ᵥ v = l v := by
  have he : ∑ i, v i • (Pi.single i 1 : X) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [dotProduct_comm,dotProduct]
  conv_rhs => rw [← he,map_sum]
  simp only [components,map_smul,smul_eq_mul]

private theorem matrix_inv (d : Quantum.TorusAtlas.State) (x : X) :
    atPoint (u.q d) x * atPoint (g (u.z d)).b x = 1 := by
  ext i j
  have w := congrArg (eval x) (congrFun (congrFun (g (u.z d)).reverse i) j)
  simpa [Quantum.TorusAtlas.Atlas.q,atPoint,Matrix.mul_apply,act,delta,Matrix.one_apply,
    apply_ite] using w

theorem up_eq (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t) (t : ℝ) (x : X) (l : Cov) :
    (frame b γ ε hr).up (jet (horizontal t) x) l =
      atPoint (g (u.z (γ t))).b x *ᵥ components l := by
  apply (Lorentz.frame_up_eq (horizontal_pos b γ t x) l _).mpr
  intro v
  let w : X := atPoint (g (u.z (γ t))).b x *ᵥ components l
  change l v = ambient b γ (t,x) (fderiv ℝ (horizontal t) x w)
    (fderiv ℝ (horizontal t) x v)
  rw [ambient_sym]
  change l v = Lorentz.induced (ambient b γ) (jet (horizontal t) x) v w
  unfold w
  rw [pullback,Matrix.mulVec_mulVec,matrix_inv,Matrix.one_mulVec,dotProduct_comm,
    components_apply]

/-- The structure function in the shift bracket uses the actual nonconstant
    spatial inverse and the two lapse differentials on the covering torus. -/
theorem bracket_shift (hr : ∀ t ∈ Ioo (-ε) ε, RegularAt b γ t)
    (N : X → ℝ) (S : X → X) (M : X → ℝ) (T : X → X) (t : ℝ) (x : X) :
    shiftBracket (frame b γ ε hr) N S M T (horizontal t) x =
      fderiv ℝ T x (S x) - fderiv ℝ S x (T x) +
        atPoint (g (u.z (γ t))).b x *ᵥ
          components (N x • fderiv ℝ M x - M x • fderiv ℝ N x) := by
  rw [shiftBracket,up_eq]

#print axioms up_eq
#print axioms bracket_shift

end Einstein
end ADM.Slice
