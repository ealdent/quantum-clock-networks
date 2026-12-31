import SliceEndpointSupport
import SliceEndpointComparison

/-! # A continuously parameterized band of characteristic roots -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω]


structure Band (Ω : Type) [TopologicalSpace Ω] where
  r : C(Ω,ℝ)
  a : C(Ω,ℝ)
  b : C(Ω,ℝ)
  pos : ∀ ξ, 0 < r ξ
  gap : ∀ ξ, b ξ < a ξ

variable (p : Band Ω)

def Band.Positive : Prop := ∀ ξ, 0 < p.b ξ

def Band.Rows (t : ℝ) (X Y Z : C(Ω,ℝ)) : Prop :=
  (∀ ξ, X ξ = p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t)) ∧
  (∀ ξ, Y ξ = p.r ξ * (halfSq (p.a ξ) (p.b ξ) / (Real.sqrt (q (p.a ξ) (p.b ξ) t))^3)) ∧
  (∀ ξ, Z ξ = (p.r ξ)^2 * (halfSq (p.a ξ) (p.b ξ) / q (p.a ξ) (p.b ξ) t))

def Band.Law {A : Type} [NormedRing A] [NormedSpace ℝ A] (D : C(Ω,ℝ) →L[ℝ] A) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z ∧ D X * D Y = D Z

theorem cont_g (a b : C(Ω,ℝ)) (n : ℕ) : Continuous (fun ξ => g (a ξ) (b ξ) n) := by
  unfold g halfSq
  fun_prop

theorem cont_w (a b : C(Ω,ℝ)) (n : ℕ) : Continuous (fun ξ => w (a ξ) (b ξ) n) := by
  unfold w halfSq
  fun_prop

theorem cont_d (a b : C(Ω,ℝ)) (n : ℕ) : Continuous (fun ξ => d (a ξ) (b ξ) n) := by
  match n with
  | 0 => exact continuous_const
  | 1 => simp only [d]; fun_prop
  | n+2 => exact (cont_g a b n).neg.div_const _

def Band.D (n : ℕ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.r ξ * d (p.a ξ) (p.b ξ) n,p.r.continuous.mul (cont_d _ _ n)⟩

def Band.G (n : ℕ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.r ξ * g (p.a ξ) (p.b ξ) n,p.r.continuous.mul (cont_g _ _ n)⟩

def Band.W (n : ℕ) : C(Ω,ℝ) :=
  ⟨fun ξ => (p.r ξ)^2 * w (p.a ξ) (p.b ξ) n,(p.r.continuous.pow 2).mul (cont_w _ _ n)⟩
#print axioms cont_g
#print axioms cont_w
#print axioms cont_d

end Endpoint

end ADM.Slice
