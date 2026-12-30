import TorusStripeTidal
import TorusSpacetime

/-! # Normal tidal observations from the four-dimensional Levi-Civita curvature -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf)
open Helix (constField eval_constField)
open Homogeneous (ADMAt)

variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u}

/-- Spacetime component Rⁿᵢₙⱼ written in leaf data. -/
def radialCurvature (H : ℝ) (f : Leaf) : Tensor R :=
  constField (3*(-4*H)^2/16) • f.m.q - ricci chart f.m.G - f.S • f.K + act f.K f.A

theorem electric_eq (f : Leaf) :
    electric H f = act f.m.b (constField (H^2) • f.m.q - radialCurvature H f) := by
  rw [electric,radialCurvature,act_sub,act_scale,f.m.inverse,act_add,act_sub,act_sub,
    act_scale,f.m.inverse,act_scale,f.up_K,← act_assoc f.m.b f.K f.A,f.up_K]
  funext i j
  apply eval_ext; intro x
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,map_add,map_sub,map_mul,
    eval_constField]
  ring

theorem radial_agree (hg : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (x : Point) (i j : I) :
    Spacetime.Geometry.riemann b γ τ x none (some i) none (some j) =
      eval x (radialCurvature H (leaf b (γ τ)) j i) := by
  rw [Spacetime.Geometry.riemann_eq hg,Spacetime.Riemann,
    Spacetime.curvature_eq (Spacetime.coefficients_eq hg),
    Spacetime.radial (Spacetime.evolution hg.self_of_nhds),Spacetime.start]
  rfl

/-- Normal-normal projection of Riemann minus the constant curvature part,
with the first spatial index raised. Lowering the timelike index gives the minus sign. -/
def tidalMatrix (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (x : Point) (j i : I) : ℝ :=
  let m := (leaf b (γ τ)).m
  ∑ k, eval x (m.b j k) * (H^2 * eval x (m.q k i) -
    Spacetime.Geometry.riemann b γ τ x none (some i) none (some k))

theorem tidalMatrix_eq (hg : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (x : Point) (j i : I) :
    tidalMatrix b γ τ x j i = eval x (electric H (leaf b (γ τ)) j i) := by
  rw [electric_eq]
  simp only [tidalMatrix,radial_agree hg,act,map_sum,map_mul,map_sub,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eval_constField]

def tidalSquare (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (x : Point) : ℝ :=
  ∑ j, ∑ i, tidalMatrix b γ τ x j i * tidalMatrix b γ τ x i j

theorem tidalSquare_eq (hg : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (x : Point) :
    tidalSquare b γ τ x = eval x (tidal H (leaf b (γ τ))) := by
  simp only [tidalSquare,tidalMatrix_eq hg,tidal,diag,act,map_sum,map_mul]

#print axioms radial_agree
#print axioms tidalSquare_eq

end ADM.Quantum.TorusAtlas.Stripe
