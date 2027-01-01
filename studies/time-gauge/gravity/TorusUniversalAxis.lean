import TorusUniversalMonotone
import TorusUniversalPlateau

/-! # Replace a raw shear momentum while holding every other coordinate fixed -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite.Quadrature (setY Y mirror)

def sigma := Real.sqrt 2 * b.unit * ρ.val

theorem sigma_pos : 0 < sigma b ρ :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) b.positive) ρ.property

theorem single_odd (a v : ℝ) : single a (-v) = -single a v := by
  rw [single,single,neg_sq,radial,radial,mul_neg]

theorem replaceQ (g : Fin 5) (z : Labels) (y : ℝ) :
    rawQ b ρ b.unit (setY (.inl g) z y) = rawQ b ρ b.unit z := by
  refine Prod.ext (funext fun j => ?_) (funext fun i => funext fun k => ?_)
  · by_cases e : j = g
    · subst j; simp [setY,rawQ]
    · simp [setY,rawQ,e]
  · simp [rawQ,setY,sumLabel,diffLabel]

theorem replaceP (ha : 0 < a) (g : Fin 5) (z : Labels) (y : ℝ) :
    bound ha (rawP b ρ b.unit (setY (.inl g) z y)) =
      (Function.update (bound ha (rawP b ρ b.unit z)).1 g (single a (sigma b ρ*y)),
       (bound ha (rawP b ρ b.unit z)).2) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases e : j = g
    · subst j; simp [setY,rawP,bound_hom,sigma]
    · simp [setY,rawP,bound_hom,e]
  · ext i
    simp [bound_wave,rawP,setY,sumLabel,diffLabel]

theorem replace (ha : 0 < a) (g : Fin 5) (z : Labels) (y : ℝ) :
    data b ρ ha b.unit s (setY (.inl g) z y) =
      atP (data b ρ ha b.unit s z) g (single a (sigma b ρ*y)) := by
  rw [data,replaceQ,replaceP]
  rfl

#print axioms replace
#print axioms sigma_pos

end ADM.Quantum.TorusAtlas.Clip.Universal
