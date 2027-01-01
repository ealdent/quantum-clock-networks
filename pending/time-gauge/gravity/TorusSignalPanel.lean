import TorusSignalStencil
import TorusAntiWickLattice

/-! # Sufficient hypotheses on the clipped symbol, localized at just three slots -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site)

abbrev Labels := AllMode → ℂ

def shear (g : Fin 5) (z : Labels) := z (.inl g)
def plus (j : Site) (z : Labels) := z (.inr (j,true))
def minus (j : Site) (z : Labels) := z (.inr (j,false))

def change (g : Fin 5) (j : Site) (s t : ℝ) (z : Labels) : Labels
  | .inl i => if i = g then s • z (.inl i) else z (.inl i)
  | .inr p => if p.1 = j then t • z (.inr p) else z (.inr p)

def hom (g : Fin 5) (X P : E) (z : Labels) : E :=
  (shear g z).re • X + (shear g z).im • P

def wave (j : Site) (Q₀ Q₁ P₀ P₁ : E) (z : Labels) : E :=
  (plus j z + minus j z).re • Q₀ + (plus j z - minus j z).im • Q₁ +
  (plus j z + minus j z).im • P₀ + (-(plus j z - minus j z).re) • P₁

/-- Width factors belong to X, P, Q₀, Q₁, P₀, P₁. The positive limit
    parameter u is the square root of Planck's constant. -/
structure Panel (g : Fin 5) (j : Site) (F : ℝ → Labels → ℝ) (H : E → ℝ)
    (K : Set E) (d X P Q₀ Q₁ P₀ P₁ : E) where
  y : ℝ → Labels → E
  h : ℝ → Labels → E
  w : ℝ → Labels → E
  C : ℝ
  pos : 0 < C
  smooth : ∀ x ∈ K, ContDiffAt ℝ 3 H x
  compact : IsCompact K
  center : d ∈ K
  measurable : ∀ u, 0 < u → Measurable (F u)
  bounded : ∀ u, 0 < u → ∃ B : ℝ, ∀ z, |F u z| ≤ B
  remainder : ∀ z, Tendsto (fun u => y u z) (𝓝[>] 0) (𝓝 d)
  exact_h : ∀ z, ∀ᶠ u in 𝓝[>] (0:ℝ), h u z = u • hom g X P z
  exact_w : ∀ z, ∀ᶠ u in 𝓝[>] (0:ℝ), w u z = u • wave j Q₀ Q₁ P₀ P₁ z
  small_h : ∀ u, 0 < u → ∀ z, ‖h u z‖ ≤ C*u*‖shear g z‖
  small_w : ∀ u, 0 < u → ∀ z, ‖w u z‖ ≤ C*u*(‖plus j z‖ + ‖minus j z‖)
  rectangle : ∀ u, 0 < u → ∀ z s t, band s → band t → y u z + s • h u z + t • w u z ∈ K
  eval : ∀ u, 0 < u → ∀ z s t, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1 ∨ t = 0) →
    F u (change g j s t z) = H (y u z + s • h u z + t • w u z)

def stencil (g : Fin 5) (j : Site) (F : ℝ → Labels → ℝ) (u : ℝ) (z : Labels) :=
  stagger (fun s t => F u (change g j s t z)) / (4*u^3)

#print axioms Panel.eval
#print axioms stencil
end ADM.Quantum.AntiWick.Infinite.Signal
