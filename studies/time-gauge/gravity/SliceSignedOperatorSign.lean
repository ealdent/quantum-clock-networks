import SliceSignedOperatorTwist

/-! # Scalar purity only needs a common orientation on each separate support -/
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

/-- Different scalarizations may select opposite signs. -/
def CoOriented (m : Mean Ω) : Prop :=
  ∀ ξ ∈ m.support, ∀ η ∈ m.support, 0 < p.r ξ * p.r η

theorem pure_iff_coOriented (m : Mean Ω) (hl : p.Law m.avg) :
    p.Pure m ↔ p.CoOriented m := by
  constructor
  · intro hp ξ hξ η hη
    rw [(hp ξ hξ η hη).1]
    exact mul_self_pos.mpr (p.ne η)
  intro ho
  have he {ξ η : Ω} (hξ : ξ ∈ m.support) (hη : η ∈ m.support) :
      p.orientation ξ = p.orientation η := by
    have hr (i : Ω) : p.orientation i * p.r i = |p.r i| := p.orientation_rate i
    have ha : p.orientation ξ * p.orientation η = 1 := by
      apply mul_right_cancel₀ (ho ξ hξ η hη).ne'
      rw [mul_mul_mul_comm,hr,hr,← abs_mul,abs_of_pos (ho ξ hξ η hη),one_mul]
    have hh : p.orientation η * p.orientation η = 1 :=
      DFunLike.congr_fun p.orientation_sq η
    calc
      _ = p.orientation ξ * (p.orientation η * p.orientation η) := by rw [hh,mul_one]
      _ = _ := by rw [← mul_assoc,ha,one_mul]
  have hL : p.positive.Law m.avg := by
    obtain ⟨i,hi⟩ := m.nonempty
    have hm (f : C(Ω,ℝ)) : m.avg (p.orientation * f) = p.orientation i * m.avg f := by
      rw [← smul_eq_mul (p.orientation i),← map_smul]
      exact m.congr fun ξ hξ => by
        rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,he hξ hi]
    have hh : p.orientation i * p.orientation i = 1 :=
      DFunLike.congr_fun p.orientation_sq i
    filter_upwards [hl] with t ht
    obtain ⟨X,Y,Z,hrows,h⟩ := ht
    refine ⟨_,_,_,p.positive_rows hrows,?_⟩
    rw [hm,hm,mul_mul_mul_comm,hh,one_mul,h]
  intro ξ hξ η hη
  have hr := (m.rate p.positive hL hξ).trans (m.rate p.positive hL hη).symm
  change p.orientation ξ * p.r ξ = p.orientation η * p.r η at hr
  rw [he hξ hη] at hr
  have hη' : p.orientation η ≠ 0 := left_ne_zero_of_mul
    (show p.orientation η * p.r η ≠ 0 from (p.orientation_rate η).trans_ne
      (abs_ne_zero.mpr (p.ne η)))
  obtain ⟨ha,hb⟩ := m.endpoints p.positive hL hξ hη
  change p.a ξ = p.a η at ha
  change p.b ξ = p.b η at hb
  refine ⟨mul_left_cancel₀ hη' hr,?_,?_⟩
  · change (p.a ξ + p.b ξ)/2 = (p.a η + p.b η)/2
    rw [ha,hb]
  · change halfSq (p.a ξ) (p.b ξ) = halfSq (p.a η) (p.b η)
    rw [ha,hb]

theorem pureOn_of_coOriented (hs : p.NormalReadings S)
    (ho : ∀ (φ : Op E →L[ℝ] ℝ) (h1 : φ 1 = 1)
      (hp : ∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V),
      (∀ U ∈ readAlgebra D S, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U) →
      p.Law D.avg → p.CoOriented (asMean D h1 hp)) :
    p.PureOn D S := by
  intro φ h1 hp hm hl
  exact (p.pure_iff_coOriented _ (asMean_law D S p h1 hp hm hs hl)).mpr (ho φ h1 hp hm hl)

#print axioms pure_iff_coOriented
#print axioms pureOn_of_coOriented

end Band
end ADM.Slice.Signed
