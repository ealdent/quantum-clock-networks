import SliceEndpointScalarize

/-! # Endpoint bands with a nonvanishing signed rate -/
noncomputable section
namespace ADM.Slice.Signed
open Pair ContinuousMeter Filter Set
open Endpoint (q halfSq Mean readAlgebra mem_readAlgebra asMean)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

structure Band (Ω : Type) [TopologicalSpace Ω] where
  r : C(Ω,ℝ)
  a : C(Ω,ℝ)
  b : C(Ω,ℝ)
  ne : ∀ ξ, r ξ ≠ 0
  gap : ∀ ξ, b ξ < a ξ

namespace Band

variable {Ω : Type} [TopologicalSpace Ω] (p : Band Ω)

/-- The same two roots with unit rate. -/
def unit : Endpoint.Band Ω := ⟨1,p.a,p.b,fun _ => one_pos,p.gap⟩

def mid : C(Ω,ℝ) := p.unit.mid

def widthSq : C(Ω,ℝ) := p.unit.widthSq

theorem width_pos (ξ : Ω) : 0 < p.widthSq ξ := p.unit.width_pos ξ

def root (t : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t), by unfold q; fun_prop⟩

def Rows (t : ℝ) (X Y Z : C(Ω,ℝ)) : Prop :=
  (∀ ξ, X ξ = p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t)) ∧
  (∀ ξ, Y ξ = p.r ξ * (halfSq (p.a ξ) (p.b ξ) / (Real.sqrt (q (p.a ξ) (p.b ξ) t))^3)) ∧
  (∀ ξ, Z ξ = (p.r ξ)^2 * (halfSq (p.a ξ) (p.b ξ) / q (p.a ξ) (p.b ξ) t))

def Law {A : Type} [NormedRing A] [NormedSpace ℝ A] (D : C(Ω,ℝ) →L[ℝ] A) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z ∧ D X * D Y = D Z

def NormalReadings (S : Set C(Ω,ℝ)) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z ∧ X ∈ S

variable [CompactSpace Ω]

def Pure (m : Mean Ω) : Prop :=
  ∀ ξ ∈ m.support, ∀ η ∈ m.support,
    p.r ξ = p.r η ∧ p.mid ξ = p.mid η ∧ p.widthSq ξ = p.widthSq η

theorem positive_near :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ : Ω, 0 < q (p.a ξ) (p.b ξ) t := p.unit.positive_near

theorem row_exists :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z := by
  filter_upwards [p.unit.row_exists] with t ht
  obtain ⟨X,Y,Z,hX,hY,hZ⟩ := ht
  refine ⟨p.r * X,p.r * Y,p.r^2 * Z,?_,?_,?_⟩
  · intro ξ
    rw [ContinuousMap.mul_apply,hX]
    simp only [unit,ContinuousMap.one_apply,one_mul]
  · intro ξ
    rw [ContinuousMap.mul_apply,hY]
    simp only [unit,ContinuousMap.one_apply,one_mul]
  · intro ξ
    rw [ContinuousMap.mul_apply,ContinuousMap.pow_apply,hZ]
    simp only [unit,ContinuousMap.one_apply,one_pow,one_mul]

theorem normalReadings_iff (S : Set C(Ω,ℝ)) :
    p.NormalReadings S ↔ ∀ᶠ t in 𝓝 (0:ℝ), p.root t ∈ S := by
  constructor
  · intro h
    filter_upwards [h] with t ht
    obtain ⟨X,Y,Z,hX,hm⟩ := ht
    rwa [show p.root t = X from ContinuousMap.ext (fun ξ => (hX.1 ξ).symm)]
  · intro h
    filter_upwards [h,p.row_exists] with t hm ht
    obtain ⟨X,Y,Z,hX⟩ := ht
    exact ⟨X,Y,Z,hX,(show p.root t = X from
      ContinuousMap.ext (fun ξ => (hX.1 ξ).symm)) ▸ hm⟩

end Band

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E) (S : Set C(Ω,ℝ)) (p : Band Ω)
  {φ : Op E →L[ℝ] ℝ}


theorem asMean_law (h1 : φ 1 = 1)
    (hp : ∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V)
    (hm : ∀ U ∈ readAlgebra D S, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U)
    (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    p.Law (asMean D h1 hp).avg := by
  filter_upwards [hs,hl] with t ht hu
  obtain ⟨X,Y,Z,hX,he⟩ := hu
  obtain ⟨X',_,_,hX',hs'⟩ := ht
  have hx : X = X' := ContinuousMap.ext fun ξ => (hX.1 ξ).trans (hX'.1 ξ).symm
  have hmem : D.avg X ∈ readAlgebra D S := mem_readAlgebra D S (hx.symm ▸ hs')
  refine ⟨X,Y,Z,hX,?_⟩
  change φ (D.avg X) * φ (D.avg Y) = φ (D.avg Z)
  rw [← (hm _ hmem _).1,he]

/-- Every scalarization multiplicative on measured normal readings has
constant signed data on its support when the operator law holds. -/
def Band.PureOn : Prop :=
  ∀ (φ : Op E →L[ℝ] ℝ) (h1 : φ 1 = 1)
    (hp : ∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V),
    (∀ U ∈ readAlgebra D S, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U) →
    p.Law D.avg → p.Pure (asMean D h1 hp)

#print axioms Band.row_exists
#print axioms Band.normalReadings_iff
#print axioms asMean_law

end ADM.Slice.Signed
