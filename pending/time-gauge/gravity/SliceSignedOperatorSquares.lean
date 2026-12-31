import SliceSignedOperatorMoments
import SliceEndpointMomentBase

/-! # Signed scalar purity forces sharp operator moments -/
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

theorem Pure.identity {m : Mean Ω} (hp : p.Pure m) :
    m.avg p.total * m.avg p.weight =
      m.avg p.signedWidth * (m.avg p.signedWidth * m.avg p.weight) +
      3 * (m.avg (p.weight*p.mid) * m.avg (p.weight*p.mid)) := by
  obtain ⟨ξ,hξ⟩ := m.nonempty
  have hb (η : Ω) (hη : η ∈ m.support) : p.signedWidth η = p.signedWidth ξ := by
    obtain ⟨hr,_,hs⟩ := hp η hη ξ hξ
    simp only [signedWidth,ContinuousMap.mul_apply,hr,hs]
  have hu (η : Ω) (hη : η ∈ m.support) : p.weight η = p.weight ξ := by
    obtain ⟨hr,_,hs⟩ := hp η hη ξ hξ
    simp only [weight,ContinuousMap.mul_apply,hr,hs]
  have hv (η : Ω) (hη : η ∈ m.support) : (p.weight*p.mid) η = (p.weight*p.mid) ξ := by
    rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,hu η hη,(hp η hη ξ hξ).2.1]
  have hw (η : Ω) (hη : η ∈ m.support) : p.total η = p.total ξ := by
    simp only [total,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      hu η hη,hb η hη,(hp η hη ξ hξ).2.1]
  rw [m.eval _ hw,m.eval _ hu,m.eval _ hb,m.eval _ hv]
  simp only [total,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    smul_eq_mul]
  ring

/-- Detect a single operator identity in the closed readout algebra. Neither
the individual second moments nor all products of input functions are assumed
to have readings in this algebra. -/
theorem weighted_identity
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) (hp : p.PureOn D S) :
    D.avg p.total * D.avg p.weight =
      D.avg p.signedWidth * (D.avg p.signedWidth * D.avg p.weight) +
      (3:ℝ) • (D.avg (p.weight*p.mid) * D.avg (p.weight*p.mid)) := by
  obtain ⟨hB,hU,hV,hW⟩ := p.read_moments D S hs hl
  let R := readAlgebra D S
  have ht := R.sub_mem (R.mul_mem hW hU) (R.add_mem (R.mul_mem hB (R.mul_mem hB hU))
    (R.smul_mem (R.mul_mem hV hV) (3:ℝ)))
  by_contra hn
  obtain ⟨φ,h1,hN,hφ,hm⟩ := Endpoint.read_character D S hc ht (sub_ne_zero.mpr hn)
  have hj := Pure.identity p (hp φ h1 hφ hm hl)
  have he : φ (D.avg p.total * D.avg p.weight -
      (D.avg p.signedWidth * (D.avg p.signedWidth * D.avg p.weight) +
        (3:ℝ) • (D.avg (p.weight*p.mid) * D.avg (p.weight*p.mid)))) = 0 := by
    rw [map_sub,map_add,map_smul,smul_eq_mul,(hm _ hW _).1,(hm _ hB _).1,
      (hm _ hB _).1,(hm _ hV _).1,sub_eq_zero]
    exact hj
  rw [he,abs_zero] at hN
  exact hn (sub_eq_zero.mp (norm_eq_zero.mp hN.symm))

private theorem squares {x y z : E}
    (hy : y = D.avg p.signedWidth x)
    (hz : D.avg p.weight z = D.avg (p.weight*p.mid) x)
    (hk : D.avg p.total x = D.avg p.signedWidth y + (3:ℝ) • D.avg (p.weight*p.mid) z) :
    D.variance p.signedWidth 1 x y + 3 * D.variance p.mid p.weight x z = 0 := by
  have ha : D.form 1 y y = D.form p.signedWidth x y := by
    rw [D.form_symm p.signedWidth,Readout.form,Readout.form,D.one,
      ContinuousLinearMap.one_apply,hy]
  have hb : D.form p.weight z z = D.form (p.weight*p.mid) x z := by
    rw [D.form_symm (p.weight*p.mid),Readout.form,Readout.form,hz]
  have ht : D.form p.total x x =
      D.form p.signedWidth x y + 3 * D.form (p.weight*p.mid) x z := by
    rw [Readout.form,hk,inner_add_right,Complex.add_re,inner_smul_right_eq_smul,
      Complex.smul_re,smul_eq_mul]
    rfl
  rw [total,D.form_add,D.form_smul] at ht
  rw [Readout.variance,Readout.variance,one_mul,ha,hb]
  linarith only [ht]

/-- A strictly positive weight permits recovery from the range of its average.
In particular the signed width, hence the orientation, is already sharp. -/
theorem sharp_moments
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) (hp : p.PureOn D S) :
    p.signedWidth ∈ D.sharp ∧ p.mid ∈ D.sharp := by
  have hi := p.weighted_identity D S hc hs hl hp
  obtain ⟨_,hU,hV,_⟩ := p.read_moments D S hs hl
  have hcomm := Endpoint.commute_in_readings D S hc hU hV
  have hzero (v : E) :
      D.variance p.signedWidth 1 (D.avg p.weight v)
        (D.avg p.signedWidth (D.avg p.weight v)) = 0 ∧
      D.variance p.mid p.weight (D.avg p.weight v) (D.avg (p.weight*p.mid) v) = 0 := by
    have hz := p.squares D (x:=D.avg p.weight v) (y:=D.avg p.signedWidth (D.avg p.weight v))
      (z:=D.avg (p.weight*p.mid) v) rfl (DFunLike.congr_fun hcomm.eq v)
        (DFunLike.congr_fun hi v)
    have h₁ := D.variance_nonneg p.signedWidth 1 (fun _ => zero_le_one)
      (D.avg p.weight v) (D.avg p.signedWidth (D.avg p.weight v))
    have h₂ := D.variance_nonneg p.mid p.weight (fun ξ => (p.weight_pos ξ).le)
      (D.avg p.weight v) (D.avg (p.weight*p.mid) v)
    constructor <;> linarith only [h₁,h₂,hz]
  exact ⟨Endpoint.Moment.sharp_of_variance D (g:=1) (fun _ => one_pos) p.weight_pos
          (fun v => ⟨_,(hzero v).1⟩),
    Endpoint.Moment.sharp_of_variance D p.weight_pos p.weight_pos (fun v => ⟨_,(hzero v).2⟩)⟩

#print axioms Pure.identity
#print axioms weighted_identity
#print axioms sharp_moments

end Band
end ADM.Slice.Signed
