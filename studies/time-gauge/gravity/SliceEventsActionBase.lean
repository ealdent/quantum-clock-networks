import SliceAdmissibleTorusClass

/-! # Rank-one tests with a readout at the observed spacetime event -/
noncomputable section
namespace ADM.Slice.Events
open Filter Set Pair
open ContinuousMeter (Readout Along N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses probe probe_flat probe_swap inner_along periodic)
open LocalAction (LawAt Stays ClassData Flat)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : V → Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A : Surface} {U : Set Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟} {h : ℝ}
  {l : Cov} {B : Surface → Op E} {k : ℂ}

/-- The designated event belongs to the actual surface, including when
the rule is applied on a slightly deformed surface. -/
def Rule (U : Set Surface) (F : Ω → Frame) (D : V → Readout Ω E) (x y : X)
    (K : Module.End ℂ ↥𝒟) (k : ℂ) (P : X → ℝ) : Prop :=
  ∃ B : Surface → Op E, ∀ (Ψ : ↥𝒟) A, A ∈ U → Endpoint.TwoSite.Fits F x y A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) P 0 A) p v →
      (K Ψ).val A = k • (D (A x)).avg p v + B A (Ψ.val A)

theorem Rule.flat (hr : Rule U F D x y K k P) : Flat U F x y K := by
  obtain ⟨B,hB⟩ := hr
  intro Ψ A hU ha hz hd
  have he : Along Ψ.val A (fun ξ => deform (F ξ) P 0 A) (0:C(Ω,ℝ)) 0 :=
    fun ξ => by rw [smul_zero]; exact hd _
  rw [hB Ψ A hU ha _ _ he,hz,map_zero,map_zero,smul_zero,add_zero]

/-- The two plateau generators have different event arguments. Only
first-order closure on sections flat to first order is required. -/
structure Closure (U : Set Surface) (F : Ω → Frame) (D : V → Readout Ω E) (h : ℝ)
    (x y : X) (P Q : X → ℝ) (𝒟 : Submodule ℂ (Surface → E))
    (K L : Module.End ℂ ↥𝒟) : Prop where
  products : ∀ A, A ∈ U → Endpoint.TwoSite.Fits F x y A →
    ∀ μ ν (v : E), probe x y A μ ν v ∈ 𝒟
  first : Rule U F D x y K (-Complex.I * (h:ℂ)) P
  second : Rule U F D y x L (-Complex.I * (h:ℂ)) Q
  flat : Flat U F x y (K*L-L*K)

def Paired (U : Set Surface) (F : Ω → Frame) (D : V → Readout Ω E) (h : ℝ) : Prop :=
  ∀ x y, SlopeSeparated x y →
    ∃ (P Q : X → ℝ) (𝒟 : Submodule ℂ (Surface → E)) (K L : Module.End ℂ ↥𝒟),
      Pulses P Q x y ∧ periodic P ∧ periodic Q ∧ Closure U F D h x y P Q 𝒟 K L

/-- A local plateau and a gradient pulse. Both vanish on a common
open neighborhood elsewhere on the torus. -/
structure Pulse (x : X) (Q P : X → ℝ) (l : Cov) : Prop where
  plateau : ContDiff ℝ ∞ Q
  smooth : ContDiff ℝ ∞ P
  one : ∀ᶠ t in 𝓝 x, Q t = 1
  zero : P x = 0
  slope : fderiv ℝ P x = l
  away : ∃ y, SlopeSeparated x y ∧ ∀ᶠ t in 𝓝 y, Q t = 0 ∧ P t = 0

def mark (x : X) (a : V) (μ : V →L[ℝ] ℝ) (v : E) (A : Surface) : E :=
  μ (A x - a) • v

/-- These generators are attached to the chosen site and lapse pair.
The optional order-zero correction appears only for the plateau.
The readout depends on the actual event, without regularity assumptions. -/
structure Acts (U : Set Surface) (F : Ω → Frame) (D : V → Readout Ω E)
    (x : X) (Q P : X → ℝ) (h : ℝ) (B : Surface → Op E)
    (𝒟 : Submodule ℂ (Surface → E)) (K L R : Module.End ℂ ↥𝒟) : Prop where
  probe : ∀ a μ (v : E), mark x a μ v ∈ 𝒟
  unit : ∀ (Ψ : ↥𝒟) A, A ∈ U → FitsAt F x A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) Q 0 A) p v →
      (K Ψ).val A = (-Complex.I * (h:ℂ)) • (D (A x)).avg p v + B A (Ψ.val A)
  pulse : ∀ (Ψ : ↥𝒟) A, A ∈ U → FitsAt F x A → ∀ p v,
    Along Ψ.val A (fun ξ => deform (F ξ) P 0 A) p v →
      (L Ψ).val A = (-Complex.I * (h:ℂ)) • (D (A x)).avg p v
  raised : ∀ (Ψ : ↥𝒟) A, A ∈ U → FitsAt F x A → ∀ p v,
    Along Ψ.val A (fun ξ => compose (F ξ) Q 0 P 0 A) p v →
      (R Ψ).val A = (h:ℂ)^2 • (D (A x)).avg p v

abbrev Acts.center (α : Acts U F D x Q P h B 𝒟 K L R)
    (a : V) (μ : V →L[ℝ] ℝ) (v : E) : ↥𝒟 :=
  ⟨mark x a μ v,α.probe a μ v⟩

def Acts.test (α : Acts U F D x Q P h B 𝒟 K L R) (A : Surface)
    (μ : V →L[ℝ] ℝ) (v : E) : E :=
  ((K*L - L*K - R) (α.center (A x) μ v)).val A

/-- The choice of local domain and all three operators may depend on
the site and covector. No common unit-lapse rule is imposed. -/
structure Marks (U : Set Surface) (F : Ω → Frame) (D : V → Readout Ω E) (h : ℝ) where
  Q : X → Cov → X → ℝ
  P : X → Cov → X → ℝ
  pulse : ∀ x l, Pulse x (Q x l) (P x l) l
  repeats : ∀ x l, periodic (Q x l) ∧ periodic (P x l)
  correction : X → Cov → Surface → Op E
  domain : X → Cov → Submodule ℂ (Surface → E)
  unit : ∀ x l, Module.End ℂ ↥(domain x l)
  normal : ∀ x l, Module.End ℂ ↥(domain x l)
  shift : ∀ x l, Module.End ℂ ↥(domain x l)
  acts : ∀ x l, Acts U F D x (Q x l) (P x l) h (correction x l)
    (domain x l) (unit x l) (normal x l) (shift x l)

def Marks.Exact (r : Marks U F D h) : Prop :=
  ∀ A ∈ U, ∀ x l μ v, (r.acts x l).test A μ v = 0

#print axioms Rule.flat
#print axioms Paired
#print axioms Acts.test
#print axioms Marks.Exact

end ADM.Slice.Events
