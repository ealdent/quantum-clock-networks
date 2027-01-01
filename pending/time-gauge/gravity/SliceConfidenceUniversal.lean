import SliceConfidenceContinuous
import SliceAnalyticFloor
import SliceResolve

/-! # A lower bound for every strongly continuous unitary group with an energy floor -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open GroupLaw Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {x : ↥(GroupLaw.domain U)} {C a σ : ℝ}

open Resolve
variable {c δ ε T : ℝ}

theorem unavoidable (hu : GroupLaw U) (hl : Lower U c) (hx : ‖x.val‖ = 1)
    (ha : 0 < a) : Unavoidable U x c a := by
  apply extend_limit hu hx
  rintro w hn ⟨y,h0,hd,hs⟩ D hD h
  have hy : ‖y 0‖ = 1 := h0 ▸ hn
  refine window ha hD (compensated_diff c hd) (fun _ hz =>
    hu.compensated_norm hl hd hs hy hz)
    (hu.compensated_lower c hd hs hy w h0 (by positivity)) ?_
  intro t ht he
  rw [compensated_boundary c hs t,← h0]
  exact h t ht he

variable {ι : Type} [Fintype ι] (D : Detector ι E)

def Reads (U : ℝ → Op E) (D : Detector ι E) (v : E) (T δ ε : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T/4 → 1-ε ≤ D.success δ t (U t v)

theorem overlap_read (hu : GroupLaw U) {v : E} (hn : ‖v‖ = 1)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (h : Reads U D v T δ ε)
    {t : ℝ} (ht : 2*δ < |t|) (hu' : |t| ≤ T/2) :
    ‖⟪v,U t v⟫_ℂ‖ ≤ 2*Real.sqrt ε := by
  have hv : |t/2| ≤ T/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hw : |-(t/2)| ≤ T/4 := by rwa [abs_neg]
  have ha := D.overlap ((hu.avg_orbit_norm (-(t/2)) v).trans hn)
    ((hu.avg_orbit_norm (t/2) v).trans hn) hd he
    (by rw [show t/2 - -(t/2) = t by ring]; exact ht) (h _ hw) (h _ hv)
  rw [← hu.inner (-(t/2)) v,← ContinuousLinearMap.mul_apply,← hu.add,
    show -(t/2)+t=t/2 by ring]
  exact ha

theorem return_bound (hu : GroupLaw U) (hl : Lower U c)
    (hx : ‖x.val‖ = 1) (hd : 0 < δ) (he : 0 ≤ ε)
    (hT : 144*δ ≤ T) (h : Reads U D x.val T δ ε) :
    Real.exp (-28*δ*((⟪x.val,energy U x⟫_ℂ).re-c)) ≤ 2*Real.sqrt ε := by
  rw [show (-28:ℝ)*δ = -14*(2*δ) by ring]
  exact unavoidable hu hl hx (by positivity) _ (by positivity)
    (fun _ ha hb => overlap_read D hu hx hd.le he h ha (by linarith))

theorem confidence_floor (hu : GroupLaw U) (hl : Lower U c)
    (hx : ‖x.val‖ = 1) (hd : 0 < δ) (he : 0 ≤ ε)
    (hT : 144*δ ≤ T) (h : Reads U D x.val T δ ε) :
    Real.exp (-56*δ*((⟪x.val,energy U x⟫_ℂ).re-c)) / 4 ≤ ε := by
  let m := (⟪x.val,energy U x⟫_ℂ).re-c
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le (return_bound D hu hl hx hd he hT h) 2
  rw [mul_pow,Real.sq_sqrt he,sq,← Real.exp_add] at h'
  change Real.exp (-56*δ*m) / 4 ≤ ε
  rw [show -56*δ*m = -28*δ*m + -28*δ*m by ring]
  unfold m
  linarith

#print axioms unavoidable
#print axioms overlap_read
#print axioms return_bound
#print axioms confidence_floor

end Confidence

end ADM.Slice
