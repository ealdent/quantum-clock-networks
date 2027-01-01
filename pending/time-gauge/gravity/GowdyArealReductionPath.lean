import GowdyArealActionRates
import GowdyArealCanonical

/-! # From ADM on a moving slice to oscillator coordinates at varying scale -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

/-- A path of slices. The moving time coordinate is distinct from its
physical orbit area. -/
structure Path where
  L : ℝ → ℝ
  T : ℝ → ℝ
  f : ℝ → Field
  g : ℝ → Field

namespace Path
variable (z : Path) (a x ε : ℝ)

def R (b : ℝ) := z.L b * z.T b
def F (b x : ℝ) := z.f b (z.T b,x)
def G (b x : ℝ) := z.g b (z.T b,x)
def U (b x : ℝ) := u (z.f b) (z.T b,x)
def W (b x : ℝ) := dx (z.f b) (z.T b,x)

def density (b x : ℝ) := z.L b * z.G b x + boundary (z.L b) (z.F b x)
def field (b x : ℝ) := Q (z.R b) (z.F b x)
def conjugate (ε b x : ℝ) := P ε (z.L b) (z.R b) (z.F b x) (z.U b x)
def scaleDensity (ε b x : ℝ) := ε * (z.G b x + z.U b x - 2 + z.F b x ^ 2/4)
def energyDensity (ε b x : ℝ) := ArealCanonical.energy (z.L b) (z.R b)
  (z.field b x) (z.conjugate ε b x) (Q (z.R b) (z.W b x))

def theta (ε b x : ℝ) := ArealAction.pull ε z.L z.T z.f z.g b x
def vel (b x : ℝ) := deriv (fun t => z.F t x) b
def qVel (b x : ℝ) := deriv (fun t => z.field t x) b
def endpoint (b x : ℝ) := deriv (fun t => z.density t x) b

/-- Field equations for the metric constraints are required at the base slice.
The derivatives of the traces are with respect to the path parameter. -/
structure Valid (z : Path) (a : ℝ) : Prop where
  hL : 0 < z.L a
  hT : 0 < z.T a
  hf : Regular (z.f a)
  hg : Regular (z.g a)
  pot : Potential (z.f a) (z.g a)
  l : DifferentiableAt ℝ z.L a
  t : DifferentiableAt ℝ z.T a
  f : ∀ x, DifferentiableAt ℝ (fun b => z.F b x) a
  g : ∀ x, DifferentiableAt ℝ (fun b => z.G b x) a
  cf : Continuous (z.vel a)
  cg : Continuous (fun x => deriv (fun b => z.G b x) a)

variable {z a ε}

theorem Valid.positive (h : z.Valid a) : 0 < z.R a := mul_pos h.hL h.hT

theorem Valid.dR (h : z.Valid a) :
    HasDerivAt z.R (deriv z.L a * z.T a + z.L a * deriv z.T a) a :=
  h.l.hasDerivAt.mul h.t.hasDerivAt

theorem Valid.area (h : z.Valid a) (x : ℝ) :
    ArealAction.clock z.L z.T z.f z.g x a = z.R a ∧
    HasDerivAt (ArealAction.clock z.L z.T z.f z.g x) (deriv z.R a) a := by
  rw [h.dR.deriv]
  exact ⟨ArealAction.clock_eq h.hT h.hL _ _ _,
    ArealAction.clock_deriv h.hT h.hL h.l.hasDerivAt h.t.hasDerivAt _ _ _⟩

theorem Valid.time (h : z.Valid a) : z.R a / z.L a = z.T a := by
  rw [R,mul_div_cancel_left₀ _ h.hL.ne']

theorem Valid.qVel_eq (h : z.Valid a) (x : ℝ) :
    z.qVel a x = deriv z.R a / (2*√(z.R a)) * z.F a x + √(z.R a) * z.vel a x :=
  (ArealCanonical.Q_hasDerivAt h.positive h.dR.differentiableAt.hasDerivAt
    (h.f x).hasDerivAt).deriv

theorem Valid.endpoint_eq (h : z.Valid a) (x : ℝ) :
    z.endpoint a x = (deriv z.L a * z.G a x +
      z.L a * deriv (fun b => z.G b x) a) +
        (deriv z.L a*z.F a x^2 + z.L a*(2*z.F a x*z.vel a x))/4 :=
  ((h.l.hasDerivAt.mul (h.g x).hasDerivAt).add
    (ArealCanonical.boundary_hasDerivAt h.l.hasDerivAt (h.f x).hasDerivAt)).deriv

theorem form (h : z.Valid a) (hε : ε^2 = 1) (x : ℝ) :
    z.theta ε a x + ε * z.endpoint a x =
      z.conjugate ε a x * z.qVel a x + z.scaleDensity ε a x * deriv z.L a -
        ε * z.energyDensity ε a x * deriv z.R a := by
  have hp := ArealAction.physical_potential ε h.hT h.hL h.hf h.hg h.pot
    h.l.hasDerivAt h.t.hasDerivAt (h.f x).hasDerivAt (h.g x).hasDerivAt (h.area x).2
  have hd : E (z.L a) (z.R a) (z.U a x) (z.W a x) = ArealAction.density (z.f a) (z.T a,x) := by
    rw [E,h.time]; rfl
  have hc := ArealCanonical.one_form_point hε h.hL h.positive (z.G a x) (z.F a x)
    (z.U a x) (z.W a x) (deriv z.L a) (deriv z.R a) (z.vel a x)
  rw [hd] at hc
  change z.theta ε a x + ε * deriv (z.L * fun b => z.G b x) a =
    ε * z.L a * z.U a x * z.vel a x +
      ε * (z.G a x + z.U a x - 2) * deriv z.L a -
      ε * ArealAction.density (z.f a) (z.T a,x) * deriv z.R a at hp
  rw [(h.l.hasDerivAt.mul (h.g x).hasDerivAt).deriv] at hp
  rw [h.endpoint_eq,h.qVel_eq,energyDensity,scaleDensity,conjugate,field]
  linear_combination hp + hc

end Path

#print axioms Path.Valid.positive
#print axioms Path.Valid.dR
#print axioms Path.Valid.area
#print axioms Path.Valid.time
#print axioms Path.Valid.qVel_eq
#print axioms Path.Valid.endpoint_eq
#print axioms Path.form

end ADM.Gowdy.ArealReduction
