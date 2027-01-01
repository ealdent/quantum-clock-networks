import SliceSignedOperatorSquares
import SliceEndpointRigidity

/-! # Remove an already sharp sign without changing measured products -/
noncomputable section
namespace ADM.Slice.Signed
open Pair ContinuousMeter Filter Set
open Endpoint (q halfSq Mean readAlgebra mem_readAlgebra asMean)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E) (S : Set C(Ω,ℝ)) (p : Band Ω)

namespace Band

omit [CompactSpace Ω] in
theorem signedWidth_ne (ξ : Ω) : p.signedWidth ξ ≠ 0 :=
  mul_ne_zero (p.ne ξ) (p.width_pos ξ).ne'

/-- The sign of r, obtained continuously from the nonzero signed width. -/
def orientation : C(Ω,ℝ) :=
  ⟨fun ξ => p.signedWidth ξ / |p.signedWidth ξ|,
    p.signedWidth.continuous.div p.signedWidth.continuous.abs
      (fun ξ => abs_ne_zero.mpr (p.signedWidth_ne ξ))⟩

omit [CompactSpace Ω] in
theorem orientation_sq : p.orientation * p.orientation = 1 := by
  ext ξ
  change p.signedWidth ξ / |p.signedWidth ξ| *
    (p.signedWidth ξ / |p.signedWidth ξ|) = 1
  rw [← sq,div_pow,sq_abs,div_self (pow_ne_zero _ (p.signedWidth_ne ξ))]

omit [CompactSpace Ω] in
theorem orientation_rate (ξ : Ω) : (p.orientation * p.r) ξ = |p.r ξ| := by
  change (p.r ξ * p.widthSq ξ / |p.r ξ * p.widthSq ξ|) * p.r ξ = |p.r ξ|
  rw [abs_mul,abs_of_pos (p.width_pos ξ),div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (abs_ne_zero.mpr (p.ne ξ)) (p.width_pos ξ).ne')]
  rw [mul_comm _ (p.r ξ),← mul_assoc,← mul_assoc,← sq,← sq,sq_abs]

def positive : Endpoint.Band Ω where
  r := p.orientation * p.r
  a := p.a
  b := p.b
  pos := fun ξ => (p.orientation_rate ξ).symm ▸ abs_pos.mpr (p.ne ξ)
  gap := p.gap

theorem orientation_sharp (hb : p.signedWidth ∈ D.sharp) :
    p.orientation ∈ D.sharp := by
  apply D.sharp_iff_indistinguishable.mpr
  intro ξ η he
  simp only [orientation,ContinuousMap.coe_mk,he _ hb]

omit [CompactSpace Ω] in
theorem positive_rows {t : ℝ} {X Y Z : C(Ω,ℝ)} (h : p.Rows t X Y Z) :
    p.positive.Rows t (p.orientation * X) (p.orientation * Y) Z := by
  refine ⟨?_,?_,?_⟩
  · intro ξ
    rw [ContinuousMap.mul_apply,h.1,← mul_assoc]
    rfl
  · intro ξ
    rw [ContinuousMap.mul_apply,h.2.1,← mul_assoc]
    rfl
  · intro ξ
    change Z ξ = ((p.orientation * p.r) ξ)^2 * _
    rw [p.orientation_rate,sq_abs]
    exact h.2.2 ξ

/-- Two sign factors cancel inside an operator product. -/
theorem oriented_product (ho : p.orientation ∈ D.sharp) (f g : C(Ω,ℝ)) :
    D.avg (p.orientation * f) * D.avg (p.orientation * g) = D.avg f * D.avg g := by
  rw [D.mem_sharp.mp ho g,← mul_assoc,← D.multiplicative_right (D.mem_sharp_iff.mp ho),
    mul_comm _ p.orientation,← mul_assoc,p.orientation_sq,one_mul]

theorem positive_law (ho : p.orientation ∈ D.sharp) (hl : p.Law D.avg) :
    p.positive.Law D.avg := by
  filter_upwards [hl] with t ht
  obtain ⟨X,Y,Z,hrows,he⟩ := ht
  refine ⟨_,_,_,p.positive_rows hrows,?_⟩
  rwa [p.oriented_product D ho]

/-- Once the orientation is sharp, rigidity of the positive band applies
with its own commutative set of measured readings. -/
theorem sharp_of_orientation
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) (ho : p.orientation ∈ D.sharp) :
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp := by
  let T := (fun f => p.orientation * f) '' S
  have hc' : ∀ f ∈ T, ∀ g ∈ T, Commute (D.avg f) (D.avg g) := by
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    change D.avg (p.orientation*f) * D.avg (p.orientation*g) =
      D.avg (p.orientation*g) * D.avg (p.orientation*f)
    rw [p.oriented_product D ho,p.oriented_product D ho,(hc f hf g hg).eq]
  have hs' : p.positive.NormalReadings T := by
    filter_upwards [hs] with t ht
    obtain ⟨X,Y,Z,hrows,hX⟩ := ht
    exact ⟨_,_,_,p.positive_rows hrows,X,hX,rfl⟩
  obtain ⟨hr,ha,hb⟩ :=
    p.positive.sharp_of_law D T hc' hs' (p.positive_law D ho hl)
  change p.orientation * p.r ∈ D.sharp at hr
  have herr := D.sharp.mul_mem ho hr
  rw [← mul_assoc,p.orientation_sq,one_mul] at herr
  exact ⟨herr,ha,hb⟩

#print axioms orientation_sq
#print axioms orientation_rate
#print axioms oriented_product
#print axioms positive_law
#print axioms sharp_of_orientation

end Band
end ADM.Slice.Signed
