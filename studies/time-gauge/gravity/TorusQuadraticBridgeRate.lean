import TorusQuadraticBridgeRemove

/-! Convert the auxiliary energy parameter to the physical Planck constant.
The estimates are uniform in the initial unit ball. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open Noise (meter)

/-- The cutoff makes the error exponentially small in a logarithmic
number of momentum shells. It does not appear in either evolution. -/
def scale (h : ℝ) : ℝ := -(2 * log h)

theorem scale_exp {h : ℝ} (hh : 0 < h) : exp (-scale h) = h^2 := by
  rw [scale,neg_neg,two_mul,Real.exp_add,Real.exp_log hh,sq]

theorem scale_infty : Tendsto scale (𝓝[>] 0) atTop := by
  have h := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (show (0:ℝ) < 2 by norm_num))
  exact tendsto_neg_atBot_atTop.comp h

private theorem powers {h D : ℝ} (hh : 0 < h) (hd : 1 ≤ D) (hu : h*D ≤ 1) :
    let p := (h*D)^((1:ℝ)/18)
    0 < p ∧ p ≤ 1 ∧ h^2 ≤ p^19 ∧ p^18 = h*D ∧ p^36 = (h*D)^2 := by
  let p := (h*D)^((1:ℝ)/18)
  have hD := zero_lt_one.trans_le hd
  have hp : 0 < p := by unfold p; positivity
  have hf : p ≤ 1 := Real.rpow_le_one (by positivity) hu (by norm_num)
  have he : p^18 = h*D := by
    unfold p
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hq : p^36 = (h*D)^2 := by rw [← he,← pow_mul]
  refine ⟨hp,hf,?_,he,hq⟩
  refine (pow_le_pow_left₀ hh.le (le_mul_of_one_le_right hh.le hd) 2).trans ?_
  rw [← hq,show 36 = 19 + 17 by decide,pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hf)

theorem rate_power (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ D : ℝ, 1 ≤ scale β.hbar → scale β.hbar ≤ D →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → square (meter β ρ w 0) x.val ≤ (β.hbar * D)^2 →
      ∀ t, |t| ≤ a → ‖clockU β ρ w t x - evolution β ρ w t x‖^36 ≤
        C * (β.hbar * D^19) := by
  obtain ⟨C,hC,hc⟩ := uncut w ρ
  have ha := w.pos
  refine ⟨(C*a)^18 + 2^36,by positivity,?_⟩
  intro β hm D hs hd x hx he t ht
  have hD := hs.trans hd
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hh := β.hbar_pos
  rcases le_total (β.hbar*D) 1 with hu|hu
  · let p := (β.hbar*D)^((1:ℝ)/18)
    obtain ⟨hl,h₁,h₂,h₃,h₄⟩ := powers hh hD hu
    have hb := hc β hm (scale β.hbar) p hs hl h₁ ((scale_exp hh).trans_le h₂)
      ((mul_le_mul_of_nonneg_left hd hh.le).trans_eq h₃.symm) x hx (he.trans_eq h₄.symm) t ht
    have hb' := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC.le)
      (pow_nonneg hl.le 19))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : (0:ℝ) ≤ 2^36)) (by positivity : 0 ≤ β.hbar * D^19))
    apply le_of_mul_le_mul_left _ (pow_pos hh 18)
    have hq := pow_le_pow_left₀ (by positivity) hb' 18
    rw [mul_pow,mul_pow (C*a),← pow_mul,← pow_mul p,mul_comm (19:ℕ),pow_mul p,h₃] at hq
    exact hq.trans_eq (by ring)
  · have hv : 1 ≤ β.hbar*D^19 := hu.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by decide : (19:ℕ) ≠ 0)) hh.le)
    have hn : ‖clockU β ρ w t x - evolution β ρ w t x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 36).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ (C*a)^18)).trans
        (le_mul_of_one_le_right (by positivity) hv))

/-- The norm estimate of the comparison in its root form. -/
theorem rate (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ D : ℝ, 1 ≤ scale β.hbar → scale β.hbar ≤ D →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → square (meter β ρ w 0) x.val ≤ (β.hbar * D)^2 →
      ∀ t, |t| ≤ a → ‖clockU β ρ w t x - evolution β ρ w t x‖ ≤
        C * β.hbar ^ ((1:ℝ)/36) * D ^ ((19:ℝ)/36) := by
  obtain ⟨C,hC,h⟩ := rate_power w ρ
  refine ⟨C^((1:ℝ)/36),by positivity,?_⟩
  intro β hm D hs hd x hx he t ht
  have hD := zero_lt_one.trans_le (hs.trans hd)
  have hh := β.hbar_pos
  have hr := Real.rpow_le_rpow (by positivity) (h β hm D hs hd x hx he t ht)
    (by norm_num : (0:ℝ) ≤ 1/36)
  rw [← Real.rpow_natCast_mul (norm_nonneg _),Real.mul_rpow hC.le (by positivity),
    Real.mul_rpow hh.le (by positivity),← Real.rpow_natCast_mul hD.le,← mul_assoc] at hr
  norm_num at hr
  exact hr

#print axioms scale_infty
#print axioms rate_power
#print axioms rate
end ADM.Quantum.Osgood.Quadratic
