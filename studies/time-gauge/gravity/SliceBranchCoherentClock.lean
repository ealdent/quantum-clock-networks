import SliceBranchCoherent
import SliceBranchPinchLimitTag

/-! # The same balanced phase pair in the direct physical clock experiment -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

def halfAmplitude : ℂ := (Real.sqrt (1/2):ℝ)

theorem balanced (ζ : ℂ) (hζ : ‖ζ‖=1) :
    ‖halfAmplitude‖^2 + ‖halfAmplitude*ζ‖^2 = 1 := by
  rw [norm_mul,hζ,mul_one,halfAmplitude,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  norm_num

theorem half_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z : E) :
    normalized (halfAmplitude • z) = normalized z := by
  have hr : 0 < Real.sqrt (1/2) := by positivity
  rw [normalized,normalized,norm_smul,halfAmplitude,Complex.norm_real,
    Real.norm_of_nonneg hr.le,Complex.ofReal_mul,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),mul_one]

theorem prepare_phase (ψ χ : ℝ → ↥neutral) (ζ : ℂ) (h : ℝ) :
    prepare ψ χ halfAmplitude (halfAmplitude*ζ) h = plus (ψ h) (ζ • χ h) := by
  rw [prepare,mul_smul,← smul_add,half_scale]
  rfl

theorem prepare_signs (ψ χ : ℝ → ↥neutral) (h : ℝ) :
    prepare ψ χ halfAmplitude halfAmplitude h = plus (ψ h) (χ h) ∧
    prepare ψ χ halfAmplitude (-halfAmplitude) h = minus (ψ h) (χ h) := by
  constructor
  · simpa only [mul_one,one_smul] using prepare_phase ψ χ 1 h
  simpa only [mul_neg_one,neg_smul,one_smul,plus,minus,sub_eq_add_neg] using
    prepare_phase ψ χ (-1) h


/-- Every finite measurement in the commutant obeys the same full-law
bound. The number of outcomes can vary freely with the separation error. -/
theorem Contrast.povm {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Fintype ι] {P : ADM.Slice.Pair.Op E} {x y : E} {ε : ℝ}
    (h : Contrast P x y ε) (D : Resolve.Detector ι E)
    (hc : ∀ i, Commute (D.effect i) P) :
    ∑ i, |born (D.effect i) x - born (D.effect i) y| ≤ 8*ε := by
  classical
  let d (i : ι) := born (D.effect i) x - born (D.effect i) y
  let S := Finset.univ.filter fun i => 0 ≤ d i
  let L := D.event S - D.event Sᶜ
  have he (T : Finset ι) : Commute (D.event T) P :=
    Commute.sum_left _ _ _ fun i _ => hc i
  have hL : Commute L P := (he S).sub_left (he Sᶜ)
  have htot : D.event Sᶜ = 1 - D.event S := by
    rw [eq_sub_iff_add_eq,add_comm,Resolve.Detector.event,Resolve.Detector.event,
      Finset.sum_add_sum_compl,D.total]
  have hn : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    rw [one_mul,show L = D.event S - D.event Sᶜ from rfl,htot,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      sub_sub_eq_add_sub, norm_sub_rev]
    exact event_reflection D S z
  have hm (z : E) : born L z = (∑ i ∈ S, born (D.effect i) z) -
      ∑ i ∈ Sᶜ, born (D.effect i) z := by
    rw [born,show L = D.event S - D.event Sᶜ from rfl,ContinuousLinearMap.sub_apply,
      inner_sub_right,Complex.sub_re,D.event_sum,D.event_sum]
    rfl
  have hp : ∑ i ∈ S, |d i| = ∑ i ∈ S, d i :=
    Finset.sum_congr rfl fun _ hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
  have hq : ∑ i ∈ Sᶜ, |d i| = -(∑ i ∈ Sᶜ, d i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge fun hv =>
      Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hv⟩))
  have ha : ∑ i, |d i| = born L x - born L y := by
    rw [← Finset.sum_add_sum_compl S,hp,hq,hm,hm]
    unfold d
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    ring
  change ∑ i, |d i| ≤ _
  rw [ha,born,born,← Complex.sub_re]
  exact (Complex.re_le_norm _).trans (h.gap L hL hn)

#print axioms Contrast.povm

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}
variable (hr : Reads q₁ q₂ D) (hD : 0 ≤ D)
variable (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
  (n : ℝ → ℕ) (hn : Tendsto n (𝓝[>] 0) atTop)
include hr hD hb hψ hχ hn

/-- All relative phases give asymptotically identical complete late-bin
laws. This comparison does not postulate a branch measurement at launch. -/
theorem direct :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ζ ξ : ℂ, ‖ζ‖ = 1 → ‖ξ‖ = 1 →
      ∀ t : ℝ, |t| ≤ D →
      let U := clockU (atPlanck β h) ρ w t
      let K := meter a ρ j p₁ p₂ h
      ∑ k, |Sample.prob K (n h) (U (plus (ψ h) (ζ • χ h))) k -
             Sample.prob K (n h) (U (plus (ψ h) (ξ • χ h))) k| < δ := by
  intro δ hδ
  have hj := hr w hb β ρ ψ χ hψ hχ n hn
  filter_upwards [Branch.synchronous q₁ q₂ hj hD one_pos (half_pos hδ)] with h hh ζ ξ hζ hξ t ht
  have h₁ := ((hh _ _ (balanced ζ hζ)).2 t ht).law
  have h₂ := ((hh _ _ (balanced ξ hξ)).2 t ht).law
  rw [packetState,prepare_phase,norm_mul,hζ,mul_one] at h₁
  rw [packetState,prepare_phase,norm_mul,hξ,mul_one] at h₂
  exact (Pinch.triangle _ _ _ h₁ h₂).trans_eq (add_halves _)

theorem signs :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ D →
      let U := clockU (atPlanck β h) ρ w t
      let K := meter a ρ j p₁ p₂ h
      ∑ k, |Sample.prob K (n h) (U (plus (ψ h) (χ h))) k -
             Sample.prob K (n h) (U (minus (ψ h) (χ h))) k| < δ := by
  intro δ hδ
  filter_upwards [direct hr hD w hb β ρ ψ χ hψ hχ n hn δ hδ] with h hh t ht
  simpa only [neg_smul,one_smul,plus,minus,sub_eq_add_neg] using
    hh 1 (-1) norm_one (by rw [norm_neg,norm_one]) t ht

#print axioms prepare_signs
#print axioms direct
#print axioms signs
end ADM.Slice.Branch.Coherent
