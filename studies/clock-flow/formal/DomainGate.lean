import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The physical norm and the graph norm. The second component is
the derivative iH of the translation representation. The two maps
can have different domains. No bounded energy assumption on H. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}

structure Graph (G E : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  put : G →ₗ[ℂ] E
  rate : G →ₗ[ℂ] E
  size : ∀ x, ‖x‖ = ‖put x‖+‖rate x‖

variable {g : Graph G E}

/-- A bounded self-adjoint operator preserving the domain, with a
bounded commutator there. R is its Cayley resolvent. -/
structure CayleyData (g : Graph G E) (K R : G →ₗ[ℂ] G) (r : ℝ) where
  full : E →ₗ[ℂ] E
  rel : ∀ x, g.put (K x) = full (g.put x)
  real : ∀ w, (inner ℂ w (full w)).im = 0
  bound : 0 ≤ r
  delta : ∀ x, ‖g.rate (K x)-full (g.rate x)‖ ≤ r*‖g.put x‖
  solves : ∀ x, R x-I • K (R x)=x

def step (R : G →ₗ[ℂ] G) (x : G) := (2:ℂ) • R x-x

namespace CayleyData
variable (p : CayleyData g K R r)
include p

theorem expand (v : E) : ‖v-I • p.full v‖^2=‖v‖^2+‖p.full v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,norm_I,one_mul]
  have k : RCLike.re (I*inner ℂ v (p.full v))=0 := by
    change (I*inner ℂ v (p.full v)).re=0
    simp [p.real]
  rw [k,mul_zero,sub_zero]

theorem lower (v : E) : ‖v‖ ≤ ‖v-I • p.full v‖ := by
  nlinarith [p.expand v,norm_nonneg v,norm_nonneg (v-I • p.full v),sq_nonneg ‖p.full v‖]

theorem control (x : G) : ‖x‖ ≤ (1+r)*‖x-I • K x‖ := by
  have v := p.lower (g.put x)
  rw [← p.rel,← map_smul,← map_sub] at v
  have u := p.lower (g.rate x)
  have l : g.rate x - I • p.full (g.rate x) =
      g.rate (x-I • K x)+I • (g.rate (K x)-p.full (g.rate x)) := by
    rw [map_sub,map_smul,smul_sub]
    abel
  rw [l] at u
  have t := u.trans (norm_add_le _ _)
  rw [norm_smul,norm_I,one_mul] at t
  rw [g.size,g.size (x-I • K x)]
  nlinarith [p.delta x,p.bound,norm_nonneg (g.rate (x-I • K x))]

theorem preserve (v : G) : ‖g.put (step R v)‖=‖g.put v‖ := by
  have h : step R v = R v + I • K (R v) := by
    unfold step
    rw [two_smul,show R v+R v-v=R v+(R v-v) by abel]
    have k := p.solves v
    linear_combination (norm := abel) k
  have w : g.put (R v)-I • p.full (g.put (R v))=g.put v := by
    rw [← p.rel,← map_smul,← map_sub,p.solves]
  rw [h,map_add,map_smul,p.rel,← w,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),inner_smul_right]
  have i : RCLike.re (I*inner ℂ (g.put (R v)) (p.full (g.put (R v))))=0 := by
    change (I*inner ℂ (g.put (R v)) (p.full (g.put (R v)))).re=0
    simp [p.real]
  rw [i,mul_zero,add_zero,sub_zero]

end CayleyData
end ClockFlow.Control
