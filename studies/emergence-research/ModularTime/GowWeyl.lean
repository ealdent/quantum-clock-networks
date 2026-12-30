import ModularTime.GowThreshold
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/-! One displacement on an arbitrary regular state, allowing a
spectator Hilbert space. A and B are the strong derivatives at zero,
so in the Schrödinger realization they are iXψ and iPψ. -/

structure Probe (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  V : ℝ → E ≃ₗᵢ[ℂ] E
  U0 : ∀ x, U 0 x=x
  V0 : ∀ x, V 0 x=x
  group : ∀ s t : ℝ, ∀ x, U s (U t x)=U (s+t) x
  weyl : ∀ s t : ℝ, ∀ x, U s (V t x)=
    Complex.exp (-(s:ℂ)*t*Complex.I) • V t (U s x)

structure Input (w : Probe E) where
  ψ : E
  unit : ‖ψ‖=1
  A : E
  B : E
  dA : HasDerivAt (fun u : ℝ => w.U u ψ) A 0
  dB : HasDerivAt (fun u : ℝ => w.V u ψ) B 0

namespace Probe

theorem back (w : Probe E) (u : ℝ) (x y : E) :
    ⟪x,w.U u y⟫_ℂ=⟪w.U (-u) x,y⟫_ℂ := by
  have a := (w.U (-u)).inner_map_map x (w.U u y)
  rw [w.group,neg_add_cancel,w.U0] at a
  exact a.symm

theorem twist (w : Probe E) (u v : ℝ) (x : E) :
    ⟪w.U (-u) (w.V v x),w.V v x⟫_ℂ =
      Complex.exp (-(u:ℂ)*v*Complex.I)*⟪x,w.U u x⟫_ℂ := by
  rw [← w.back,w.weyl,inner_smul_right,(w.V v).inner_map_map]

theorem mapped (F : E ≃ₗᵢ[ℂ] E) {g : ℝ → E} {y : E} {a : ℝ}
    (d : HasDerivAt g y a) : HasDerivAt (fun u => F (g u)) (F y) a :=
  ((F.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt a d

end Probe

namespace Input
variable {w : Probe E} (x : Input w)

def χ (u : ℝ) := ⟪x.ψ,w.U u x.ψ⟫_ℂ
def change (u : ℝ) := ⟪w.U (-u) x.ψ,x.A⟫_ℂ

theorem χ_zero : x.χ 0=1 := by
  simp [χ,w.U0,inner_self_eq_norm_sq_to_K,x.unit]

theorem move (u : ℝ) : HasDerivAt (fun v => w.U v x.ψ) (w.U u x.A) u := by
  have p : HasDerivAt (fun v => w.U (v-u) x.ψ) x.A u := by
    have d : HasDerivAt (fun v => w.U v x.ψ) x.A (u-u) := by rw [sub_self]; exact x.dA
    simpa only [Function.comp_def,one_smul] using d.scomp (h:=fun v => v-u) u ((hasDerivAt_id' u).sub_const u)
  simpa only [w.group,show ∀ v : ℝ, u+(v-u)=v by intro v;ring] using Probe.mapped (w.U u) p

theorem dχ (u : ℝ) : HasDerivAt x.χ (x.change u) u := by
  unfold χ change
  rw [← w.back]
  simpa only [inner_zero_left,add_zero] using
    (hasDerivAt_const u x.ψ).inner ℂ (x.move u)

end Input
end ModularTime.Gowdy

