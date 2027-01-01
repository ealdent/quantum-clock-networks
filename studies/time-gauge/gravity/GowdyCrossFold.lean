import GowdyCrossFoldTune
import GowdyCrossTurn

/-! # Opposite mean velocities at the same reading, with arbitrary fixed charges -/
noncomputable section
namespace ADM.Gowdy.Cross.Fold
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Set Cauchy Noether
open Canonical (secondOriginal slice_trace develop)
variable {A B C m : ℝ} {φ ψ γ : Field}

def DoubleReadings (φ ψ γ : Field) :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, c < 0 ∧ ∀ y ∈ Ico c 0, ∃ a b : ℝ,
    -δ < a ∧ a < 0 ∧ 0 < b ∧ b < δ ∧
    logMean φ a = y ∧ logMean φ b = y ∧
    0 < deriv (logMean φ) a ∧ deriv (logMean φ) b < 0 ∧
    ∀ x : ℝ, Scale.area 1 φ ψ γ (exp a,x) < 1 ∧ 1 < Scale.area 1 φ ψ γ (exp b,x)

theorem collision (n j m : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ A B C φ ψ γ, Solution A B C m φ ψ γ ∧
      Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 ∧ ¬ DiagonalOn φ ψ (𝓝 (1,0)) ∧
      (∀ t : ℝ, 0 < t → N φ ψ t = n ∧ J φ ψ t = j) ∧
      logMean φ 0 = 0 ∧ deriv (logMean φ) 0 = 0 ∧
      deriv (deriv (logMean φ)) 0 = -k ∧ DoubleReadings φ ψ γ := by
  obtain ⟨A,B,C,φ,ψ,γ,h,hr,hd,hq,he,hz,ha⟩ :=
    prescribe n j (-k) m (.inr (neg_neg_of_pos hk))
  refine ⟨A,B,C,φ,ψ,γ,h,hr,hd,hq,he,hz,ha,?_⟩
  intro δ hδ
  have hc := (mean_rate h.phi 0).continuousAt
  obtain ⟨c,hc',hv⟩ := Turn.levels hc hz (ha.trans_lt (neg_neg_of_pos hk)) hδ
  rw [he] at hc' hv
  refine ⟨c,hc',?_⟩
  intro y hy
  obtain ⟨a,b,h₁,h₂,h₃,h₄,ea,eb,da,db⟩ := hv y hy
  rw [zero_sub] at h₁
  rw [zero_add] at h₄
  refine ⟨a,b,h₁,h₂,h₃,h₄,ea,eb,da,db,?_⟩
  intro x
  rw [Scale.area_eq zero_lt_one _ _ _ _ (exp_pos a),
    Scale.area_eq zero_lt_one _ _ _ _ (exp_pos b),one_mul,one_mul]
  exact ⟨exp_lt_one_iff.mpr h₂,one_lt_exp_iff.mpr h₃⟩

/-- Even after choosing one particular history, a single-valued calibration of
its mean cannot recover the orbit area in any neighborhood of the turn. -/
theorem DoubleReadings.no_decoder (hd : DoubleReadings φ ψ γ) (x : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℝ) :
    ¬ ∀ t ∈ Ioo (-δ) δ, f (logMean φ t) = Scale.area 1 φ ψ γ (exp t,x) := by
  intro h
  obtain ⟨c,hc,hy⟩ := hd δ hδ
  obtain ⟨a,b,ha,ha',hb,hb',ea,eb,_,_,ht⟩ := hy c ⟨le_rfl,hc⟩
  have h₁ := h a ⟨ha,ha'.trans hδ⟩
  have h₂ := h b ⟨(neg_neg_of_pos hδ).trans hb,hb'⟩
  rw [ea] at h₁
  rw [eb] at h₂
  exact ((ht x).1.trans (ht x).2).ne (h₁.symm.trans h₂)

#print axioms collision
#print axioms DoubleReadings.no_decoder

end ADM.Gowdy.Cross.Fold
