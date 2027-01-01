import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Polarized Gowdy fields in areal coordinates

Real partial derivatives on the positive-time half-plane. The spatial
coordinate may be taken on the universal cover of the circle. Periodicity
is independent of the local vacuum equations.
-/

noncomputable section
namespace ADM.Gowdy
open Filter
open scoped Topology

abbrev Field := ℝ × ℝ → ℝ

def dt (f : Field) (p : ℝ × ℝ) : ℝ := deriv (fun t => f (t,p.2)) p.1
def dx (f : Field) (p : ℝ × ℝ) : ℝ := deriv (fun x => f (p.1,x)) p.2

/-- Both first and second coordinate derivatives exist for positive t,
and the mixed derivatives agree. No equation of motion is included. -/
structure Regular (f : Field) : Prop where
  t : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun s => f (s,p.2)) (dt f p) p.1
  x : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun y => f (p.1,y)) (dx f p) p.2
  tt : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun s => dt f (s,p.2)) (dt (dt f) p) p.1
  tx : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun s => dx f (s,p.2)) (dt (dx f) p) p.1
  xt : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun y => dt f (p.1,y)) (dx (dt f) p) p.2
  xx : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun y => dx f (p.1,y)) (dx (dx f) p) p.2
  mixed : ∀ p : ℝ × ℝ, 0 < p.1 → dt (dx f) p = dx (dt f) p

def wave (φ : Field) (p : ℝ × ℝ) : ℝ :=
  dt (dt φ) p + dt φ p / p.1 - dx (dx φ) p

def energy (φ : Field) (p : ℝ × ℝ) : ℝ :=
  p.1/2 * (dt φ p ^ 2 + dx φ p ^ 2)

def flux (φ : Field) (p : ℝ × ℝ) : ℝ :=
  p.1 * dt φ p * dx φ p

/-- Torre (2.2) and (2.3) in a common sign convention for the wave operator. -/
def Reduced (φ γ : Field) : Prop :=
  ∀ p : ℝ × ℝ, 0 < p.1 → wave φ p = 0 ∧ dt γ p = energy φ p ∧ dx γ p = flux φ p

def secondary (φ γ : Field) (p : ℝ × ℝ) : ℝ :=
  dt (dt γ) p - dx (dx γ) p - (dx φ p ^ 2 - dt φ p ^ 2) / 2

theorem dt_congr {f g : Field} (h : ∀ p : ℝ × ℝ, 0 < p.1 → f p = g p)
    (p : ℝ × ℝ) (hp : 0 < p.1) : dt f p = dt g p := by
  have e : (fun s => f (s,p.2)) =ᶠ[𝓝 p.1] (fun s => g (s,p.2)) := by
    filter_upwards [lt_mem_nhds hp] with s hs
    exact h (s,p.2) hs
  exact e.deriv_eq

theorem dx_congr {f g : Field} (h : ∀ p : ℝ × ℝ, 0 < p.1 → f p = g p)
    (p : ℝ × ℝ) (hp : 0 < p.1) : dx f p = dx g p := by
  have e : (fun x => f (p.1,x)) = (fun x => g (p.1,x)) :=
    funext fun x => h (p.1,x) hp
  rw [dx, dx, e]

#print axioms dt_congr
#print axioms dx_congr

end ADM.Gowdy
