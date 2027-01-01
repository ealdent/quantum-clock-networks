import TorusQuadraticTwoPointBridge

/-! # Removing the common regulator with no source time fixed -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}


theorem uncut (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ L p : ℝ, 1 ≤ L → 0 < p → p ≤ 1 → exp (-L) ≤ p^19 → β.hbar * L ≤ p^18 →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ r, |r| ≤ a → square (meter β ρ w r) x.val ≤ p^36 →
      ∀ t, |t| ≤ a → β.hbar * ‖between (clockU β ρ w) r t x - between (evolution β ρ w) r t x‖^2 ≤
        C * |t-r| * p^19 := by
  obtain ⟨D,hD,hd⟩ := matrix_comparison w
  obtain ⟨E,hE,heOsc⟩ := oscillator_error w
  obtain ⟨A,hA,ha⟩ := compare w ρ (fun β => clockU β ρ w) (fun β => clockK β ρ w)
    (fun β _ => fockPath_deriv β ρ w) (Pair.Edge.energy_growth_from w ρ)
    ⟨D,hD,fun β => hd β ρ⟩
  obtain ⟨B,hB,hb⟩ := compare w ρ (fun β => evolution β ρ w) (fun β => oscillator β ρ w)
    (fun β _ => path_deriv β ρ w) (load_growth w ρ) ⟨E,hE,fun β => heOsc β ρ⟩
  refine ⟨2*(A+B),by positivity,?_⟩
  intro β hm L p hL hp hu ht hd x hx r hr he t ht'
  have h := dist_triangle (between (clockU β ρ w) r t x)
    (between (reference β ρ w L p) r t x) (between (evolution β ρ w) r t x)
  rw [dist_comm (between (reference β ρ w L p) r t x)] at h
  simp only [dist_eq_norm] at h
  have hc := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans add_sq_le) β.hbar_pos.le
  linarith only [hc,ha β hm L p hL hp hu ht hd x hx r hr he t ht',
    hb β hm L p hL hp hu ht hd x hx r hr he t ht']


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
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ r, |r| ≤ a → square (meter β ρ w r) x.val ≤ (β.hbar * D)^2 →
      ∀ t, |t| ≤ a → ‖between (clockU β ρ w) r t x - between (evolution β ρ w) r t x‖^36 ≤
        C * (β.hbar * D^19) := by
  obtain ⟨C,hC,hc⟩ := uncut w ρ
  have ha := w.pos
  refine ⟨(C*(2*a))^18 + 2^36,by positivity,?_⟩
  intro β hm D hs hd x hx r hr he t ht
  have hD := hs.trans hd
  have hp : 0 < D := zero_lt_one.trans_le hD
  have hh := β.hbar_pos
  rcases le_total (β.hbar*D) 1 with hu|hu
  · let p := (β.hbar*D)^((1:ℝ)/18)
    obtain ⟨hl,h₁,h₂,h₃,h₄⟩ := powers hh hD hu
    have hb := hc β hm (scale β.hbar) p hs hl h₁ ((scale_exp hh).trans_le h₂)
      ((mul_le_mul_of_nonneg_left hd hh.le).trans_eq h₃.symm) x hx r hr (he.trans_eq h₄.symm) t ht
    have hdiff : |t-r| ≤ 2*a := (abs_sub ..).trans ((add_le_add ht hr).trans_eq (two_mul a).symm)
    have hb' := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hC.le)
      (pow_nonneg hl.le 19))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity : (0:ℝ) ≤ 2^36)) (by positivity : 0 ≤ β.hbar * D^19))
    apply le_of_mul_le_mul_left _ (pow_pos hh 18)
    have hq := pow_le_pow_left₀ (by positivity) hb' 18
    rw [mul_pow,mul_pow (C*(2*a)),← pow_mul,← pow_mul p,mul_comm (19:ℕ),pow_mul p,h₃] at hq
    exact hq.trans_eq (by ring)
  · have hv : 1 ≤ β.hbar*D^19 := hu.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by decide : (19:ℕ) ≠ 0)) hh.le)
    have hn : ‖between (clockU β ρ w) r t x - between (evolution β ρ w) r t x‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 36).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ (C*(2*a))^18)).trans
        (le_mul_of_one_le_right (by positivity) hv))


#print axioms uncut
#print axioms rate_power
end ADM.Quantum.Osgood.Quadratic.TwoPoint
