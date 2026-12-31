import SliceContinuousActsBracket

/-! # Two-site tests using only directional rank-one evaluation rules -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite

open Filter Set ContinuousMeter Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {F : Ω → Frame} {D : Readout Ω E}
  {x y : X} {P Q : X → ℝ} {A U : Surface} {μ ν : V →L[ℝ] ℝ}
  {𝒟 : Submodule ℂ (Surface → E)} {K L : Module.End ℂ ↥𝒟} {h : ℝ}

/-- Smoothness and admissibility are requested only at the two marked sites. -/
def FitsAt (F : Ω → Frame) (x : X) (A : Surface) : Prop :=
  (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y) ∧ jet A x ∈ Multi.common F

def Fits (F : Ω → Frame) (x y : X) (A : Surface) : Prop :=
  FitsAt F x A ∧ FitsAt F y A

omit [CompactSpace Ω] in
theorem FitsAt.germ (H : SmoothFamily F) (ha : FitsAt F x A) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y ∧ jet A y ∈ Multi.common F := by
  have hs := ha.1.self_of_nhds
  have hj : ContDiffAt ℝ ∞ (jet A) x := hs.prodMk (hs.fderiv_right (by simp))
  exact ha.1.and (hj.continuousAt.eventually (H.open_common.eventually_mem ha.2))

omit [CompactSpace Ω] in
theorem Fits.good (H : SmoothFamily F) (ha : Fits F x y A) (ξ : Ω)
    {S : Finset X} (hs : ∀ p ∈ S, p = x ∨ p = y) : Good (F ξ) S A := by
  intro p hp
  have hf : FitsAt F p A := by rcases hs p hp with rfl | rfl; exact ha.1; exact ha.2
  exact (hf.germ H).mono fun _ hh => ⟨hh.1,hh.2 ξ⟩

omit [CompactSpace Ω] in
theorem FitsAt.deform (H : SmoothFamily F) (ha : FitsAt F x A)
    (ξ : Ω) (hp : ContDiff ℝ ∞ P) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (ADM.Slice.deform (F ξ) P 0 A) y := by
  filter_upwards [ha.germ H] with y hy
  have hj : ContDiffAt ℝ ∞ (jet A) y := hy.1.prodMk (hy.1.fderiv_right (by simp))
  unfold ADM.Slice.deform
  simpa only [Pi.zero_apply,map_zero,add_zero,Function.comp_def] using
    (hp.contDiffAt (x:=y)).smul (((F ξ).smoothAt (hy.2 ξ)).comp y hj)

omit [CompactSpace Ω] in
theorem FitsAt.near (H : SmoothFamily F) (ha : FitsAt F x A)
    (hu : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ U y) :
    ∀ᶠ t in 𝓝 (0:ℝ), FitsAt F x (line A U t) := by
  have hd := Deformation.jet_line_deriv (ha.1.self_of_nhds.differentiableAt (by simp))
    (hu.self_of_nhds.differentiableAt (by simp))
  have hz : jet (line A U 0) x ∈ Multi.common F := by rw [line_zero]; exact ha.2
  filter_upwards [hd.continuousAt.eventually (H.open_common.eventually_mem hz)] with t ht
  refine ⟨?_,ht⟩
  filter_upwards [ha.1,hu] with _ h₁ h₂
  exact h₁.add (contDiffAt_const.smul h₂)

omit [CompactSpace Ω] in
theorem Fits.near (H : SmoothFamily F) (ha : Fits F x y A) (ξ : Ω) (hp : ContDiff ℝ ∞ P) :
    ∀ᶠ t in 𝓝 (0:ℝ), Fits F x y (line A (deform (F ξ) P 0 A) t) :=
  (ha.1.near H (ha.1.deform H ξ hp)).and (ha.2.near H (ha.2.deform H ξ hp))

/-- Separate finite-site lapse probes. Each has a plateau at its own
site and vanishes identically near the other. -/
structure Pulses (P Q : X → ℝ) (x y : X) : Prop where
  smooth₁ : ContDiff ℝ ∞ P
  smooth₂ : ContDiff ℝ ∞ Q
  left₁ : ∀ᶠ r in 𝓝 x, P r = 1
  left₂ : ∀ᶠ r in 𝓝 x, Q r = 0
  right₁ : ∀ᶠ r in 𝓝 y, P r = 0
  right₂ : ∀ᶠ r in 𝓝 y, Q r = 1

theorem Pulses.swap (hp : Pulses P Q x y) : Pulses Q P y x :=
  ⟨hp.smooth₂,hp.smooth₁,hp.right₂,hp.right₁,hp.left₂,hp.left₁⟩

/-- A single evaluation product, centered at an arbitrary surface A. -/
def probe (x y : X) (A : Surface) (μ ν : V →L[ℝ] ℝ) (v : E) (B : Surface) : E :=
  (μ (B x - A x) * ν (B y - A y)) • v

/-- The action is prescribed only when the family of derivatives is a
scalar continuous function of the label times a fixed vector. A correction
may depend arbitrarily on the surface and on which generator is tested. -/
def Rule (F : Ω → Frame) (D : Readout Ω E) (x y : X) (K : Module.End ℂ ↥𝒟)
    (k : ℂ) (d : Ω → Surface → Surface) : Prop :=
  ∃ B : Surface → Op E, ∀ (Ψ : ↥𝒟) A, Fits F x y A → ∀ p v,
    Along Ψ.val A (fun ξ => d ξ A) p v →
      (K Ψ).val A = k • D.avg p v + B A (Ψ.val A)

theorem Rule.swap {k : ℂ} {d : Ω → Surface → Surface} (h : Rule F D x y K k d) :
    Rule F D y x K k d := by
  obtain ⟨B,hB⟩ := h
  exact ⟨B,fun Ψ A ha => hB Ψ A ha.symm⟩

/-- Only first-order closure on sections flat to order one is needed. -/
def Flat (F : Ω → Frame) (x y : X) (J : Module.End ℂ ↥𝒟) : Prop :=
  ∀ (Ψ : ↥𝒟) A, Fits F x y A → Ψ.val A = 0 →
    (∀ U, HasDerivAt (fun t => Ψ.val (line A U t)) 0 0) → (J Ψ).val A = 0

theorem Rule.flat {k : ℂ} {d : Ω → Surface → Surface} (h : Rule F D x y K k d) :
    Flat F x y K := by
  obtain ⟨B,hB⟩ := h
  intro Ψ A ha hz hd
  have he : Along Ψ.val A (fun ξ => d ξ A) (0:C(Ω,ℝ)) 0 :=
    fun ξ => by rw [smul_zero]; exact hd _
  rw [hB Ψ A ha _ _ he,hz,map_zero,map_zero,smul_zero,add_zero]

/-- A concrete pair of normal actions and the actual spatial bracket,
all on the same domain. -/
structure Closure (F : Ω → Frame) (D : Readout Ω E) (h : ℝ)
    (x y : X) (P Q : X → ℝ) (𝒟 : Submodule ℂ (Surface → E))
    (K L : Module.End ℂ ↥𝒟) : Prop where
  products : ∀ A, Fits F x y A → ∀ μ ν (v : E), probe x y A μ ν v ∈ 𝒟
  first : Rule F D x y K (-Complex.I * (h:ℂ)) (fun ξ => deform (F ξ) P 0)
  second : Rule F D x y L (-Complex.I * (h:ℂ)) (fun ξ => deform (F ξ) Q 0)
  bracket : Rule F D x y (K*L-L*K) ((h:ℂ)^2) (fun ξ => compose (F ξ) P 0 Q 0)

#print axioms Fits.near
#print axioms Rule.flat
end ADM.Slice.Endpoint.TwoSite
