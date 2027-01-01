import ClockFlow.Folding
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ContinuousMapZero
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! A sharp continuous test with no assumption of an interior density.
The positive functional ν can include atoms or a singular measure.
Functions on [0,1] are tested by continuous extensions to the real line. -/
noncomputable section
namespace ClockFlow.Interval
open Real
abbrev Field := C(ℝ,ℝ)

def Jet (f g : Field) := ∀ x : ℝ, HasDerivAt f (g x) x

structure Reading (a b : ℝ) where
  ν : Field →ₗ[ℝ] ℝ
  pos : ∀ f : Field, (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) → 0 ≤ ν f
  mass : ν 1 = 1-a-b
  left : 0 < a
  right : 0 < b

variable {s r a b : ℝ} {u v f g : Field}

namespace Reading
variable (L : Reading a b)

def mean : Field →ₗ[ℝ] ℝ where
  toFun f := L.ν f + a*f 0 + b*f 1
  map_add' f g := by simp [mul_add]; ring
  map_smul' c f := by simp; ring

theorem mean_one : L.mean 1 = 1 := by simp [mean,L.mass]; ring

theorem positive (f : Field) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) : 0 ≤ L.mean f :=
  add_nonneg (add_nonneg (L.pos f h) (mul_nonneg L.left.le (h _ (Set.left_mem_Icc.mpr zero_le_one))))
    (mul_nonneg L.right.le (h _ (Set.right_mem_Icc.mpr zero_le_one)))

def form (s : ℝ) (f g : Field) := L.ν (g*g) - s^2 * (L.mean (f*f) - (L.mean f)^2)

def mixed (s : ℝ) (u v f g : Field) :=
  L.ν (v*g) - s^2 * (L.mean (u*f) - L.mean u * L.mean f)

def Gap (s : ℝ) := ∀ f g, Jet f g → 0 ≤ L.form s f g

theorem expand (s : ℝ) (u v f g : Field) (c : ℝ) :
    L.form s (u+c • f) (v+c • g) =
      L.form s u v + 2*c*L.mixed s u v f g + c^2*L.form s f g := by
  have sq (x y : Field) :
      (x+c • y)*(x+c • y) = x*x + (2*c) • (x*y) + (c^2) • (y*y) := by
    ext t
    simp
    ring
  unfold form mixed
  rw [sq,sq]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem dual (p : L.Gap s) (h : Jet u v) (k : Jet f g) :
    (L.mixed s u v f g)^2 ≤ L.form s u v * L.form s f g := by
  let A := L.form s u v
  let B := L.mixed s u v f g
  let D := L.form s f g
  have all (c : ℝ) : 0 ≤ A + 2*c*B + c^2*D := by
    rw [← show L.form s (u+c • f) (v+c • g) = A + 2*c*B + c^2*D from L.expand _ _ _ _ _ _]
    apply p
    intro x
    exact (h x).add ((k x).const_mul c)
  have d : 0 ≤ D := p f g k
  change B^2 ≤ A*D
  rcases d.eq_or_lt with e|e
  · by_cases z : B = 0
    · rw [z,← e]; simp
    have q := all (-(A+1)/(2*B))
    have q' : 2*(-(A+1)/(2*B))*B = -(A+1) := by field_simp
    rw [← e,mul_zero,q'] at q
    linarith
  have q := all (-B/D)
  field_simp at q
  nlinarith

end Reading
end ClockFlow.Interval
