import TorusStripeReadSchedule

/-! # A calibrated sharp observable for reading the elapsed log scale -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

variable {ψ : Preparation}

variable {B : ℝ → Detector} {L : ℝ} {τ η : ℝ → ℝ}

/-- A rescaling of an ordinary bounded self-adjoint field detector for each h.
The target x means the elapsed log scale τ(h)x. -/
def instrument (β : ScaleTT.Frame) (B : ℝ → Detector) (L : ℝ) (τ : ℝ → ℝ) (h : ℝ) :=
  ((τ h * L : ℝ):ℂ)⁻¹ • quantized β (B h) h

theorem instrument_selfAdjoint (β : ScaleTT.Frame) (B : ℝ → Detector)
    (L : ℝ) (τ : ℝ → ℝ) (h : ℝ) :
    IsSelfAdjoint (instrument β B L τ h) := by
  have he : star (quantized β (B h) h) = quantized β (B h) h := quantized_selfAdjoint _ _ _
  unfold IsSelfAdjoint instrument
  rw [star_smul,he,Complex.star_def,map_inv₀,Complex.conj_ofReal]

def result (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (ψ : Preparation)
    (B : ℝ → Detector) (L : ℝ) (τ : ℝ → ℝ) (h x : ℝ) :=
  let v := packetState β ρ w ψ h (τ h * x)
  ‖instrument β B L τ h v - (x:ℂ) • v‖

theorem Schedule.scale_error (q : Schedule β ρ w ψ L B τ η) (hL : 0 < L) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (τ h * L) * result β ρ w ψ B L τ h x =
      error β ρ w ψ (B h) L h (τ h * x) := by
  have hm := mul_pos (q.scale h hh) hL
  have hn : ((τ h * L : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have he : ‖((τ h * L : ℝ):ℂ)‖ = τ h * L := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  unfold result error
  dsimp only
  rw [← he,← norm_smul,smul_sub,instrument,ContinuousLinearMap.smul_apply,
    smul_inv_smul₀ hn,smul_smul,← Complex.ofReal_mul,mul_right_comm (τ h) L x]

theorem Schedule.result_bound (q : Schedule β ρ w ψ L B τ η) (hL : 0 < L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| * η h ≤ 1 →
      result β ρ w ψ B L τ h x ≤ (η h + η h * |x|)/L := by
  filter_upwards [self_mem_nhdsWithin,q.budget] with h h₀ hh x hx
  have he := q.precision h
  have ht := q.scale h h₀
  have hb : |τ h * x| * η h ≤ τ h := by
    rw [abs_mul,abs_of_pos ht,mul_assoc]
    exact mul_le_of_le_one_right ht.le hx
  have ht' : τ h * x ∈ Set.Icc (-(τ h / η h)) (τ h / η h) :=
    abs_le.mp ((le_div_iff₀ he).mpr hb)
  have hw := error_bound β ρ w ψ (B h) L h (div_pos ht he)
    (fun t hmem => (hh.2 t ((le_div_iff₀ he).mp (abs_le.mpr hmem))).2) ht'
  rw [← q.scale_error hL h₀,abs_mul,abs_of_pos ht] at hw
  rw [le_div_iff₀ hL,← mul_le_mul_iff_right₀ ht]
  linarith [hh.1]

theorem Schedule.uniform_result (q : Schedule β ρ w ψ L B τ η) (hL : 0 < L) (R : ℝ) :
    TendstoUniformlyOn (result β ρ w ψ B L τ) (fun _ => 0) (𝓝[>] 0) (Set.Icc (-R) R) := by
  have ht := q.accurate.const_mul R
  rw [mul_zero] at ht
  have he := (q.accurate.add (q.accurate.mul_const R)).div_const L
  rw [zero_mul,zero_add,zero_div] at he
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [q.result_bound hL,ht.eventually (gt_mem_nhds zero_lt_one),
    he.eventually (gt_mem_nhds hε)] with h hb h₁ h₂ x hx
  have hx' := abs_le.mpr hx
  have hs := hb x ((mul_le_mul_of_nonneg_right hx' (q.precision h).le).trans h₁.le)
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ result β ρ w ψ B L τ h x from
    norm_nonneg _)]
  exact hs.trans_lt ((div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hx' (q.precision h).le)) hL.le).trans_lt h₂)

#print axioms instrument_selfAdjoint
#print axioms Schedule.uniform_result

end ADM.Quantum.TorusAtlas.Stripe
