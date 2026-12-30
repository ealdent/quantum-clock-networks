import ModularTime.CliffPlanes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]

abbrev Space (K : Type*) := EuclideanSpace ℝ (K × Bool)
abbrev Label := ℝ × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def data (ω a : K → ℝ) (i j : Label) :=
  sign i.2 * sign j.2 * ∑ k, a k^2*cos (ω k*(j.1-i.1))

def vec (ω a : K → ℝ) (i : Label) : Space K :=
  WithLp.toLp 2 fun p => sign i.2 * a p.1 *
    (if p.2 then cos (ω p.1*i.1) else sin (ω p.1*i.1))

def flow (ω : K → ℝ) (t : ℝ) : Space K →ₗ[ℝ] Space K where
  toFun x := WithLp.toLp 2 fun p =>
    let z := ω p.1*t
    if p.2 then cos z * x (p.1,true) - sin z * x (p.1,false)
    else sin z * x (p.1,true) + cos z * x (p.1,false)
  map_add' x y := by
    apply PiLp.ext
    rintro ⟨k,_|_⟩ <;> simp <;> ring
  map_smul' z x := by
    apply PiLp.ext
    rintro ⟨k,_|_⟩ <;> simp <;> ring

theorem read (ω a : K → ℝ) (i j : Label) :
    ⟪vec ω a i,vec ω a j⟫_ℝ = data ω a i j := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,data,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [vec,mul_sub,cos_sub]
  ring

theorem shifted (ω a : K → ℝ) (t : ℝ) (i : Label) :
    flow ω t (vec ω a i) = vec ω a (t+i.1,i.2) := by
  apply PiLp.ext
  rintro ⟨k,_|_⟩ <;> simp [flow,vec,mul_add,cos_add,sin_add] <;> ring

omit [Fintype K] in
theorem negative (ω a : K → ℝ) (t : ℝ) (b : Bool) :
    vec ω a (t,!b) = -vec ω a (t,b) := by
  apply PiLp.ext
  rintro ⟨k,s⟩
  cases s <;> cases b <;> simp [vec,sign]

variable [DecidableEq K]
def axis (b : Bool) (k : K) : Space K := EuclideanSpace.single (k,b) 1

theorem plane (ω : K → ℝ) (k : K) :
    Plane (flow ω) (axis true k) (axis false k)
      (fun t => cos (ω k*t)) (fun t => sin (ω k*t)) where
  first := by simp [axis]
  second := by simp [axis]
  cross := by simp [axis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
  rotate t := by
    apply PiLp.ext
    rintro ⟨j,_|_⟩ <;> by_cases z : j=k <;> simp [flow,axis,EuclideanSpace.single_apply,z]
  turn t := by
    apply PiLp.ext
    rintro ⟨j,_|_⟩ <;> by_cases z : j=k <;> simp [flow,axis,EuclideanSpace.single_apply,z]
  circle t := cos_sq_add_sin_sq _

end ModularTime.Clifford.Cosine

