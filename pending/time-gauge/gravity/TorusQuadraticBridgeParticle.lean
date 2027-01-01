import TorusQuadraticBridgeRate
import TorusQuadraticLaunch
import TorusGravitonVacuum

/-! Comparison on a growing particle sector. No bound on the momenta of
the occupied modes is imposed. -/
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

open AntiWick.Infinite.Occupation (ParticleCap)

def budget (h : ℝ) (N : ℕ) := scale h * (scale h ^ 3 + (N:ℝ))

theorem particle_rate (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      1 ≤ scale β.hbar → ∀ (N : ℕ) (x : ↥neutral), ‖x‖ ≤ 1 → ParticleCap x.val N →
      ∀ t, |t| ≤ a → ‖clockU β ρ w t x - evolution β ρ w t x‖^36 ≤
        C * (β.hbar * budget β.hbar N ^ 19) := by
  obtain ⟨J,hJ,hj⟩ := launch_sharp w ρ
  obtain ⟨K,hK,hk⟩ := rate_power w ρ
  refine ⟨K*(1+J)^19,by positivity,?_⟩
  intro β hm hs N x hx hn t ht
  have hh := β.hbar_pos
  have hl := zero_lt_one.trans_le hs
  have hv : β.hbar ≤ 1 := by
    rw [← Real.log_le_log_iff hh zero_lt_one,Real.log_one]
    unfold scale at hs
    linarith
  have hb : scale β.hbar ≤ budget β.hbar N :=
    le_mul_of_one_le_right hl.le (le_add_of_le_of_nonneg (one_le_pow₀ hs) (Nat.cast_nonneg _))
  have hp := hl.trans_le hb
  have hb' := hb.trans (le_mul_of_one_le_left hp.le (le_add_of_nonneg_right hJ.le))
  have he := hj β hm (scale β.hbar) hs
    ((scale_exp hh).trans_le (pow_le_of_le_one hh.le hv (by decide))) N x.val hx hn
  have hd : J * scale β.hbar * (scale β.hbar ^ 3 + (N:ℝ)) ≤ (1+J) * budget β.hbar N := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp.le
  have hu := he.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hd hh.le) 2)
  exact (hk β hm _ hs hb' x hx hu t ht).trans_eq (by ring)

theorem power_log (n : ℕ) (hn : 0 < n) :
    Tendsto (fun h : ℝ => h * scale h ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hg : (0:ℝ) < 1 / (n:ℝ) := by positivity
  have he := ((tendsto_log_mul_rpow_nhdsGT_zero hg).const_mul (-2)).pow n
  rw [mul_zero,zero_pow hn.ne'] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht : 0 < h := hh
  rw [← mul_assoc,mul_pow,← Real.rpow_mul_natCast ht.le,one_div,inv_mul_cancel₀
    (by positivity : (n:ℝ) ≠ 0),Real.rpow_one,neg_mul,scale,mul_comm]

theorem budget_limit (N : ℕ) :
    Tendsto (fun h : ℝ => h * budget h N ^ 19) (𝓝[>] 0) (𝓝 0) := by
  have hi := (power_log 76 (by decide)).const_mul (2^19)
  rw [mul_zero] at hi
  have hL := scale_infty.eventually (eventually_ge_atTop (max 1 (N:ℝ)))
  refine squeeze_zero' ?_ ?_ hi
  · filter_upwards [self_mem_nhdsWithin,hL] with h hh hL
    have h₁ : 0 < h := hh
    have h₂ : 0 < scale h := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
    unfold budget
    positivity
  · filter_upwards [self_mem_nhdsWithin,hL] with h hh hL
    have h₁ : 0 < h := hh
    have h₂ := (le_max_left _ _).trans hL
    have h₃ : (N:ℝ) ≤ scale h ^ 3 :=
      ((le_max_right _ _).trans hL).trans (le_self_pow₀ h₂ (by decide))
    have h₄ : 0 ≤ scale h := zero_le_one.trans h₂
    have h₅ : budget h N ≤ scale h * (2 * scale h^3) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃]) h₄
    have h₆ : 0 ≤ budget h N := by unfold budget; positivity
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₆ h₅ 19) h₁.le).trans_eq (by ring)

#print axioms particle_rate
#print axioms power_log
#print axioms budget_limit
end ADM.Quantum.Osgood.Quadratic
