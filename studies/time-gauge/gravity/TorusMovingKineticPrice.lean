import TorusMovingKineticChange

/-! # Two momentum scales in a kinetic increment

The smaller scale only controls the corrected part and the correcting
gradient at the first endpoint. The change uses the larger scale.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball)
open TorusAtlas.Local (JointAt)
open TorusStaticKin (hess reduce)
open TorusLapse (Cap)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε η δ C K : ℝ} {u : Atlas s c}

namespace Kinetic

variable {z z' : Q} {a a' : R} {Y y : ℝ}

private def drift (C K : ℝ) := K + 11664*C*K

private def fluxRate (C K : ℝ) := (20 + 2058*C)*K

private def first (C K : ℝ) := 2430*C*325*K^2 + 3240*drift C K*K + fluxRate C K*K

def price (C K : ℝ) := first C K + 1620*(drift C K)^2

theorem price_pos (hc : 0 < C) (hK : 0 < K) : 0 < price C K := by
  unfold price first drift fluxRate
  positivity

private theorem price_bound (hc : 0 < C) (hk : 0 < K) (hδ : 0 ≤ δ)
    (hY : 0 ≤ Y) (hy : 0 ≤ y)
    {m d w v : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hmY : m ≤ 325*K*Y) (hmy : m ≤ K*y) (hwy : w ≤ K*y)
    (hdY : d ≤ drift C K*δ*Y) (hv : v ≤ fluxRate C K*δ*Y) :
    2430*(C*δ)*m^2 + 1620*d*(2*m + d) + v*w ≤ price C K * δ * Y * (y + δ * Y) := by
  have hd₀ := hd.trans hdY
  have hv₀ : 0 ≤ fluxRate C K*δ*Y := by unfold fluxRate; positivity
  have h₁ : m^2 ≤ 325*K*Y*(K*y) := by
    rw [sq]
    exact mul_le_mul hmY hmy hm (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hdY (by norm_num : (0:ℝ) ≤ 1620))
    (add_le_add (mul_le_mul_of_nonneg_left hmy (by norm_num : (0:ℝ) ≤ 2)) hdY)
    (by positivity) (by positivity)
  have h₃ := mul_le_mul hv hwy hw hv₀
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 2430*(C*δ))) h₂) h₃).trans
  have hp : 0 ≤ first C K * (δ*Y)^2 + 1620 * (drift C K)^2 * δ * Y * y := by
    unfold first drift fluxRate
    positivity
  unfold price first
  unfold first at hp
  linarith only [hp]

private theorem flux_bound (hh : Change z z' a a' (C*δ)) (hc : 0 < C) (hδ : 0 ≤ δ)
    (h₁ : Jets z a 2) (h₂ : Jets z' a' 2)
    {B B' : Tensor R} {f : R}
    (hB : M B ≤ K*Y) (hH : M (hess f) ≤ K*Y) (hD : W (divT chart B) ≤ K*Y)
    (hB' : M (B'-B) ≤ K*δ*Y) (hD' : W (divT chart (B'-B)) ≤ K*δ*Y) :
    W (fluxDiff a a' B B') +
      (1/2:ℝ)*W (fluxDiff a a' (gaugePart z f) (gaugePart z' f)) ≤
        fluxRate C K * δ * Y := by
  have hn := mul_nonneg hc.le hδ
  unfold fluxRate
  linarith only [hh.flux h₂ B B',hh.corrector h₁ h₂ f,hD',hB',
    mul_le_mul_of_nonneg_left hD hn,mul_le_mul_of_nonneg_left hB hn,
    mul_le_mul_of_nonneg_left hH hn]

theorem Change.estimate (hh : Change z z' a a' (C*δ)) (hc : 0 < C) (hk : 0 < K)
    (hδ : 0 ≤ δ) (hY : 0 ≤ Y) (hy : 0 ≤ y)
    (h₁ : Jets z a 2) (h₂ : Jets z' a' 2)
    {B B' : Tensor R} {f : R}
    (hB : M B ≤ K*Y) (hH : M (hess f) ≤ K*Y) (hD : W (divT chart B) ≤ K*Y)
    (hB' : M (B'-B) ≤ K*δ*Y) (hD' : W (divT chart (B'-B)) ≤ K*δ*Y)
    (hU : M (reduce (g z).b B f) ≤ K*y) (hw : W (grad chart f) ≤ K*y) :
    |avg (a' * kin (g z').q B' B') - avg (a * kin (g z).q B B)| ≤
      price C K * δ * Y * (y + δ * Y) := by
  have hd : M (B'-B) + 11664*(C*δ)*M (hess f) ≤ drift C K*δ*Y := by
    unfold drift
    linarith only [hB',mul_le_mul_of_nonneg_left hH (mul_nonneg hc.le hδ)]
  have hU' : M (reduce (g z).b B f) ≤ 325*K*Y := by
    linarith only [gauge_reduce_bound h₁.q B f,hB,hH]
  have hd₀ := add_nonneg (M_nonneg (B'-B))
    (mul_nonneg (show 0 ≤ 11664*(C*δ) by positivity) (M_nonneg (hess f)))
  have hr := weighted_secant h₁.q h₂.q hh.q h₂.abs hh.weight B B' f
  exact hr.trans (price_bound hc hk hδ hY hy (M_nonneg _) hd₀ (W_nonneg _)
    hU' hU hw hd (flux_bound hh hc hδ h₁ h₂ hB hH hD hB' hD'))

#print axioms price_pos
#print axioms Change.estimate
end Kinetic
end ADM.Quantum.Motion.Moving
