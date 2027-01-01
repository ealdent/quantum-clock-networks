import SliceEndpointTwoSite

/-! # Rank-one tests restricted to an admissible class of global surfaces -/
noncomputable section
namespace ADM.Slice.LocalAction
open Filter Set Pair
open ContinuousMeter (Readout Admissible Along mark mark_deriv N SmoothFamily admissible_line)
open Endpoint.TwoSite (Fits FitsAt Pulses probe probe_flat probe_swap inner_along)
open Sample.Binary (site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E}

/-- Only short lines along the actual outer normal directions need to
stay in the global class. The neighborhood may depend on the label. -/
def Stays (U : Set Surface) (F : Ω → Frame) (A : Surface) (P : X → ℝ) : Prop :=
  ∀ ξ, ∀ᶠ t in 𝓝 (0:ℝ), line A (deform (F ξ) P 0 A) t ∈ U

/-- The action is prescribed only when the family of derivatives is a
scalar continuous function of the label times a fixed vector. A correction
may depend arbitrarily on the surface and on which generator is tested. -/
def Rule (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) (x y : X) (K : Module.End ℂ ↥𝒟)
    (k : ℂ) (d : Ω → Surface → Surface) : Prop :=
  ∃ B : Surface → Op E, ∀ (Ψ : ↥𝒟) A, A ∈ U → Endpoint.TwoSite.Fits F x y A → ∀ p v,
    Along Ψ.val A (fun ξ => d ξ A) p v →
      (K Ψ).val A = k • D.avg p v + B A (Ψ.val A)

theorem Rule.swap {k : ℂ} {d : Ω → Surface → Surface} (h : Rule U F D x y K k d) :
    Rule U F D y x K k d := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,fun Ψ A hU ha => hB Ψ A hU ha.symm⟩

/-- Only first-order closure on sections flat to order one is needed. -/
def Flat (U : Set Surface) (F : Ω → Frame) (x y : X) (J : Module.End ℂ ↥𝒟) : Prop :=
  ∀ (Ψ : ↥𝒟) A, A ∈ U → Endpoint.TwoSite.Fits F x y A → Ψ.val A = 0 →
    (∀ U, HasDerivAt (fun t => Ψ.val (line A U t)) 0 0) → (J Ψ).val A = 0

theorem Rule.flat {k : ℂ} {d : Ω → Surface → Surface} (h : Rule U F D x y K k d) :
    Flat U F x y K := by
  obtain ⟨B,hB⟩ := h
  intro Ψ A hU ha hz hd
  have he : Along Ψ.val A (fun ξ => d ξ A) (0:C(Ω,ℝ)) 0 :=
    fun ξ => by rw [smul_zero]; exact hd _
  rw [hB Ψ A hU ha _ _ he,hz,map_zero,map_zero,smul_zero,add_zero]

/-- A concrete pair of normal actions and the actual spatial bracket,
all on the same domain. -/
structure Closure (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) (h : ℝ)
    (x y : X) (P Q : X → ℝ) (𝒟 : Submodule ℂ (Surface → E))
    (K L : Module.End ℂ ↥𝒟) : Prop where
  products : ∀ A, A ∈ U → Endpoint.TwoSite.Fits F x y A → ∀ μ ν (v : E), probe x y A μ ν v ∈ 𝒟
  first : Rule U F D x y K (-Complex.I * (h:ℂ)) (fun ξ => deform (F ξ) P 0)
  second : Rule U F D x y L (-Complex.I * (h:ℂ)) (fun ξ => deform (F ξ) Q 0)
  bracket : Rule U F D x y (K*L-L*K) ((h:ℂ)^2) (fun ξ => compose (F ξ) P 0 Q 0)

/-- The one-site lapse only uses its value and first derivative at zero. -/
structure Pulse (P : X → ℝ) (l : Cov) : Prop where
  smooth : ContDiff ℝ ∞ P
  zero : P 0 = 0
  slope : fderiv ℝ P 0 = l

/-- Evaluation rules for histories whose directional derivatives factor as p(ξ) v.
K is the unit lapse, L is the smooth lapse P and R uses their actual bracket.
The on-site correction B may depend on the surface. It is multiplied by the
lapse at the site, so it vanishes for L. No commutator is assumed. -/
structure Acts (U : Set Surface) (F : Ω → Frame) (D : Readout Ω E) (P : X → ℝ) (h : ℝ) (B : Surface → Op E)
    (𝒟 : Submodule ℂ (Surface → E)) (K L R : Module.End ℂ ↥𝒟) : Prop where
  probe : ∀ a μ (v : E), mark a μ v ∈ 𝒟
  unit : ∀ (Ψ : ↥𝒟) A, A ∈ U → Admissible F A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) 1 0 A) p v →
      (K Ψ).val A = (-Complex.I * (h:ℂ)) • D.avg p v + B A (Ψ.val A)
  pulse : ∀ (Ψ : ↥𝒟) A, A ∈ U → Admissible F A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) P 0 A) p v →
      (L Ψ).val A = (-Complex.I * (h:ℂ)) • D.avg p v
  raised : ∀ (Ψ : ↥𝒟) A, A ∈ U → Admissible F A → ∀ p v,
    Along Ψ.val A (fun ξ => compose (F ξ) 1 0 P 0 A) p v →
      (R Ψ).val A = (h:ℂ)^2 • D.avg p v

abbrev Acts.center (α : Acts U F D P h B 𝒟 K L R) (a : V) (μ : V →L[ℝ] ℝ) (v : E) : ↥𝒟 :=
  ⟨mark a μ v,α.probe a μ v⟩

/-- The slice itself supplies the center and the evaluation surface. -/
def Acts.test (α : Acts U F D P h B 𝒟 K L R) (A : Surface) (μ : V →L[ℝ] ℝ) (v : E) : E :=
  ((K*L - L*K - R) (α.center (A 0) μ v)).val A

/-- The entire operator conclusion at a single jet. -/
def LawAt (F : Ω → Frame) (D : Readout Ω E) (z : Jet) : Prop :=
  ∀ (l : Cov) (μ : V →L[ℝ] ℝ) (X Y W : C(Ω,ℝ)),
    (∀ η ξ, μ (fderiv ℝ (F ξ).n z (0,l.smulRight ((F η).n z))) = X η * Y ξ) →
    (∀ ξ, μ (z.2 ((F ξ).up z l)) = W ξ) → D.avg X * D.avg Y = D.avg W

#print axioms Rule.swap
#print axioms Rule.flat
#print axioms Acts.test
#print axioms LawAt

end ADM.Slice.LocalAction
