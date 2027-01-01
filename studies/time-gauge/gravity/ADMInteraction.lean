import ADMLocalMetric
import ADMProlongation
import LocalGenerators

/-! # Self-interacting scalar fields on the smooth configuration space
An interaction has the scalar chain rule both for spatial derivatives
and for genuine changes of the field. Constants, the field, products
and sums generate polynomial examples without assumptions on the
sign of the coupling or the range of the scalar.
-/
noncomputable section
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000

namespace Wheeler.Region
variable {J : Type} (B : Region J) (z : B.Config) (h : Fields J)

theorem velocity_real (a : ℝ) : B.velocity z (ADM.constR B.Form a) h = 0 := by
  have e := B.velocity_const z h (algebraMap ℝ R a)
  rw [B.constant.commutes] at e
  exact e

def prolong : ADM.Prolong B.space chart where
  j := {
    toFun a := (B.read z a, B.velocity z a h)
    map_zero' := by
      have he := B.velocity_const z h 0
      rw [map_zero] at he
      exact Prod.ext (map_zero _) he
    map_add' := fun a b => Prod.ext (map_add _ _ _) (B.velocity_add z a b h) }
  mul := fun a b => Prod.ext (map_mul _ _ _) (B.velocity_mul z a b h)
  constant := fun a => Prod.ext ((B.read z).commutes a) (B.velocity_real z h a)
  diff := fun i a => Prod.ext (B.read_space i a z) (B.velocity_space z a h i)

theorem prolong_apply (a : B.Form) :
    (B.prolong z h).j a = (B.read z a, B.velocity z a h) := rfl

end Wheeler.Region

namespace ADM.Quantum

structure Interaction where
  val : L
  slope : L
  spatial : ∀ i, region.space.d i val = slope * region.space.d i scalar
  field : ∀ z h, region.velocity z val h = region.read z slope * region.velocity z scalar h

namespace Interaction

def const (r : ℝ) : Interaction where
  val := constR L r
  slope := 0
  spatial i := by rw [d_const, zero_mul]
  field z h := by rw [Region.velocity_real, map_zero, zero_mul]

def variableField : Interaction where
  val := scalar
  slope := 1
  spatial i := by rw [one_mul]
  field z h := by rw [map_one, one_mul]

def plus (u v : Interaction) : Interaction where
  val := u.val + v.val
  slope := u.slope + v.slope
  spatial i := by rw [map_add, u.spatial, v.spatial, add_mul]
  field z h := by rw [Region.velocity_add, u.field, v.field, map_add, add_mul]

def product (u v : Interaction) : Interaction where
  val := u.val * v.val
  slope := u.slope * v.val + u.val * v.slope
  spatial i := by
    rw [Derivation.leibniz, u.spatial, v.spatial, smul_eq_mul, smul_eq_mul]
    ring
  field z h := by
    rw [Region.velocity_mul, u.field, v.field, map_add, map_mul, map_mul]
    ring

/-- Quadratic mass term and quartic self-coupling in the common
V(φ) = m² φ²/2 + λ φ⁴/4! convention. -/
def quartic (m c₄ : ℝ) : Interaction :=
  let sq := variableField.product variableField
  ((const (m^2/2)).product sq).plus ((const (c₄/24)).product (sq.product sq))

private theorem quad_four {A : Type} [CommRing A] (a b f : A) :
    a * (f * f) + b * ((f * f) * (f * f)) = a * f^2 + b * f^4 := by ring

theorem quartic_val (m c₄ : ℝ) (z : Q) :
    region.read z (quartic m c₄).val =
    constR R (m^2/2) * phi z ^ 2 + constR R (c₄/24) * phi z ^ 4 := by
  simp only [quartic, plus, product, const, variableField, map_add, map_mul,
    constR, AlgHom.commutes, read_scalar]
  exact quad_four _ _ _

def localState (u : Interaction) : State L :=
  ⟨0,fun _ _ => rfl,scalar,0,u.val,u.slope⟩

def state (u : Interaction) (z : Q) : State R :=
  ⟨0,fun _ _ => rfl,phi z,0,region.read z u.val,region.read z u.slope⟩

theorem local_potential (u : Interaction) (z : Q) :
    LocalPotential chart (u.state z) := by
  intro i
  simpa only [state, Region.read_space, read_scalar, map_mul] using
    congrArg (region.read z) (u.spatial i)

#print axioms Wheeler.Region.prolong
#print axioms product
#print axioms quartic_val
#print axioms local_potential

end Interaction
end ADM.Quantum
