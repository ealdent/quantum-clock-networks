import SliceLaunchPulse
import SliceLaunchPair

/-! # A remaining pair with identical normal speed separates on nearby tilted surfaces -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}

theorem isolated (ht : ∑ i, P i = 1) (hh : h ≠ 0) (hz : z ∈ common F)
    (he : ∀ k, Pulse F i₀ P h k) {a b : ι} (hab : a ≠ b)
    (hi : LaunchPair.Isolated P a b) (hd : (F a).g z.1 ≠ (F b).g z.1) :
    P a * P b = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  by_contra hn
  apply hd
  apply Sample.Binary.metric_of_response (f:=F a) (g:=F b) (z:=z) (hz a) (hz b)
  have hu : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ common F :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually ((chart F i₀).isOpen.eventually_mem hz)
  filter_upwards [hu] with L hL
  apply Sample.Binary.response_coord
  intro k
  by_contra hc
  let Z : Jet := (z.1,L)
  let w := response (F a) (F b) Z (coord k)
  let m := (F a).g z.1 (L w)
  let A := fun i j => (m (L (cross (F j) (F i) Z (coord k))):ℂ)
  apply hn
  apply LaunchPair.cross_zero ht hab hi A v
  · refine (pulse_identity F i₀ P hh hL k (he k) v m).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A,cross,(F i).unit Z (hL i),neg_neg,one_smul]
    rfl
  · have hm : 0 < m (L w) := (F a).pos Z (hL a) w hc
    have hx : (m (L w):ℂ) = A a a - A a b - A b a + A b b := by
      dsimp only [A,w]
      rw [Sample.Binary.response_cross (hL a) (hL b)]
      simp only [map_sub,Complex.ofReal_sub]
      ring
    rw [← hx]
    exact Complex.ofReal_ne_zero.mpr hm.ne'
#print axioms isolated

end Ensemble

end ADM.Slice
