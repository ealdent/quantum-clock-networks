import TorusQuadraticTwoPointRate

/-! # A bound uniform over particle sectors at the actual inlet -/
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


theorem particle_rate (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      1 ≤ scale β.hbar → ∀ (N : ℕ) (x : ↥neutral), ‖x‖ ≤ 1 → ParticleCap x.val N →
      ∀ r t, |r| ≤ a → |t| ≤ a → ‖between (clockU β ρ w) r t x - between (evolution β ρ w) r t x‖^36 ≤
        C * (β.hbar * budget β.hbar N ^ 19) := by
  obtain ⟨J,hJ,hj⟩ := launch_sharp w ρ
  obtain ⟨K,hK,hk⟩ := rate_power w ρ
  refine ⟨K*(exp (4*a)*(1+J))^19,by positivity,?_⟩
  intro β hm hs N x hx hn r t hr ht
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
  have hc : 1 ≤ exp (4*a) := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) w.pos.le)
  have hv' := hb'.trans (le_mul_of_one_le_left
    (by positivity : 0 ≤ (1+J) * budget β.hbar N) hc)
  have he' := (launch_square w ρ β hr x.val).trans
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  have hd' : square (meter β ρ w r) x.val ≤
      (β.hbar * (exp (4*a) * ((1+J) * budget β.hbar N)))^2 := he'.trans_eq (by ring)
  exact (hk β hm _ hs hv' x hx r hr hd' t ht).trans_eq (by ring)


open Pair.Escape (bounded project project_apply project_le short)

def error (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) (h r t : ℝ) :=
  ‖between (clockU (atPlanck β h) ρ w) r t x - between (evolution (atPlanck β h) ρ w) r t x‖

theorem all_particles (w : Window u a) (ρ : TorusQuantum.Width)
    {N : ℝ → ℕ} (hn : Tendsto (fun h : ℝ => h * budget h (N h) ^ 19) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x : ↥neutral, ‖x‖ ≤ 1 → ParticleCap x.val (N h) →
      ∀ r t, |r| ≤ a → |t| ≤ a → error β ρ w x h r t < ε := by
  obtain ⟨C,hC,h⟩ := particle_rate w ρ
  have hq := hn.const_mul C
  rw [mul_zero] at hq
  filter_upwards [self_mem_nhdsWithin,scale_infty.eventually (eventually_ge_atTop 1),
    hq.eventually (gt_mem_nhds (pow_pos he 36))] with r hr hs hb β hm x hx hc q t hq ht
  have hh : (atPlanck β r).hbar = r := by
    rw [atPlanck_pos β (show 0 < r from hr),AntiWick.Infinite.Packet.Chart.quantum_hbar]
  have hz := h _ (Pair.at_matched hm r) (hh.symm ▸ hs) _ x hx hc q t hq ht
  rw [hh] at hz
  exact lt_of_pow_lt_pow_left₀ 36 he.le (hz.trans_lt hb)


#print axioms particle_rate
#print axioms all_particles
end ADM.Quantum.Osgood.Quadratic.TwoPoint
