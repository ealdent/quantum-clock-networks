import SliceEndpointMomentSquares

/-! # Rigidity of the three operator moments from the endpoint law -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

variable {r s c : C(Ω,ℝ)}

/-- Sharpness of the second reading reduces the remaining lower identity
to equality in the ordinary square inequality. -/
theorem Moment.rate_sharp (hs : ∀ ω, 0 < s ω) (h : s ∈ D.sharp)
    (hp : D.avg (r*r*s) = D.avg r * D.avg (r*s)) : r ∈ D.sharp := by
  have he := Moment.reverse D hp
  rw [mul_comm (r*r) s,mul_comm r s,D.mem_sharp.mp h,D.mem_sharp.mp h,mul_assoc] at he
  apply D.mem_sharp_iff.mpr
  apply ContinuousLinearMap.ext
  intro x
  apply Moment.avg_injective D hs
  exact DFunLike.congr_fun he x

/-- Write A, B, J, K for the readings of r, rs, rsc, rs(4c²+s).
Only B and J need an explicit commutation hypothesis. -/
theorem moment_sharp (hr : ∀ ω, 0 < r ω) (hs : ∀ ω, 0 < s ω)
    (hBJ : Commute (D.avg (r*s)) (D.avg (r*s*c)))
    (hm : D.avg r * D.avg (r*s) * D.avg (r*s*((4:ℝ) • (c*c)+s)) =
      (4:ℝ) • (D.avg r * (D.avg (r*s*c) * D.avg (r*s*c))) + D.avg (r*s)^3)
    (hp : D.avg (r*r*s) = D.avg r * D.avg (r*s)) :
    s ∈ D.sharp ∧ c ∈ D.sharp ∧ r ∈ D.sharp := by
  have hw (ω : Ω) : 0 < (r*r*s) ω := mul_pos (mul_pos (hr ω) (hr ω)) (hs ω)
  have hrs (ω : Ω) : 0 < (r*s) ω := mul_pos (hr ω) (hs ω)
  have hzero (v : E) :
      D.variance s r (D.avg (r*r*s) v) (D.avg (r*s) (D.avg (r*s) v)) = 0 ∧
      D.variance c (r*s) (D.avg (r*r*s) v) (D.avg (r*s*c) (D.avg r v)) = 0 := by
    have ha := D.variance_nonneg s r (fun ω => (hr ω).le)
      (D.avg (r*r*s) v) (D.avg (r*s) (D.avg (r*s) v))
    have hb := D.variance_nonneg c (r*s) (fun ω => (hrs ω).le)
      (D.avg (r*r*s) v) (D.avg (r*s*c) (D.avg r v))
    have hz := Moment.centers D hBJ hm hp v
    constructor <;> linarith only [ha,hb,hz]
  have hs' := Moment.sharp_of_variance D (f:=s) hr hw fun v => ⟨_,(hzero v).1⟩
  have hc' := Moment.sharp_of_variance D (f:=c) hrs hw fun v => ⟨_,(hzero v).2⟩
  exact ⟨hs',hc',Moment.rate_sharp D hs hs' hp⟩

#print axioms Moment.rate_sharp
#print axioms moment_sharp

end ADM.Slice.Endpoint
