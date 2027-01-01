import GraphKinematicsReality

/-! # A full unitary completing the partial Cayley isometry at each lapse -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
open RealForm ParityCayley
variable (s : Positions D E) {q : Tensor D} {W : s.Potential} {T : s.Operator}

def before (T : s.Operator) : D →ₗ[ℂ] E := s.J - Complex.I • T.comp s.J.rangeRestrict
def after (T : s.Operator) : D →ₗ[ℂ] E := s.J + Complex.I • T.comp s.J.rangeRestrict

theorem Cayley_gram (h : s.Develops q W T) (a b : D) :
    ⟪s.before T a,s.before T b⟫_ℂ = ⟪s.after T a,s.after T b⟫_ℂ := by
  have h₀ : ⟪T (s.insertion a),s.J b⟫_ℂ = ⟪s.J a,T (s.insertion b)⟫_ℂ :=
    h.symm (s.insertion a) (s.insertion b)
  have hm := inner_eq 1 h₀
  rw [z_one] at hm
  exact hm

theorem Cayley_unitary [CompleteSpace E] [StarModule ℂ D] (h : s.Develops q W T)
    (hv : s.NoPhase W) : ∃ U : E ≃ₗᵢ[ℂ] E, ∀ a : D, U (s.before T a) = s.after T a := by
  obtain ⟨k,hk⟩ := s.fixes h hv
  have he (a : D) (ha : star a = a) : k.K (s.before T a) = s.after T a := by
    change k.K (s.J a - Complex.I • T (s.insertion a)) =
      s.J a + Complex.I • T (s.insertion a)
    rw [map_sub,k.twist,(hk a ha).1,(hk a ha).2,sub_neg_eq_add]
  have hs : Compatible ((s.before T) '' {a | star a=a}) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [←Complex.conj_eq_iff_im,←k.inner,he a ha,he b hb,s.Cayley_gram h]
  obtain ⟨r,hr⟩ := conjugation hs
  let U := k.unitary r
  have hu (a : D) (ha : star a=a) : U (s.before T a) = s.after T a := by
    change k.K (r.K (s.before T a)) = _
    rw [hr _ ⟨a,ha,rfl⟩,he a ha]
  refine ⟨U,fun a => ?_⟩
  obtain ⟨u,v,hu',hv',rfl⟩ := parts a
  simp only [map_smul,map_sub,hu u hu',hu v hv']

end Positions
#print axioms Positions.Cayley_gram
#print axioms Positions.Cayley_unitary
end ADM.GraphKinematics
