import TorusStripeReadError
import TorusOsgoodLeakage

/-! # Controlling the added anti-Wick measurement noise in the physical clock -/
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

open scoped InnerProductSpace ComplexConjugate
open MeasureTheory

theorem sensor_noise (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (S : Finset Site) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ v : ↥AntiWick.Infinite.neutral, ‖v‖ = 1 →
      ‖((sensor β ρ w S).dilate (atPlanck β l).unit).toProbe.residual v.val‖ ≤ r := by
  obtain ⟨P,hP,_,_,he⟩ := sensor_lift β ρ w S
  let K := ∑ i, (hP.symbol.grad i).cap ^ 2
  have ht := (atPlanck_limit β).mul_const K
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hr))] with l h v hv
  let b := atPlanck β l
  have hy := tower_residual (F:=(hP.dilate b.positive.le).symbol)
    (G:=((sensor β ρ w S).dilate b.unit).toProbe) (embed S)
    (he.dilate b.unit) (first_dilate hP b.positive.le) v.val
  rw [show ‖v.val‖ = 1 from hv,one_pow,mul_one] at hy
  exact le_of_sq_le_sq (hy.trans h.le) hr.le

/-- Second moment of a translated anti-Wick symbol in the actual measurement law. -/
theorem observable_square (D : Probe AllMode) {v : AntiWick.Fock AllMode} (hv : ‖v‖ ≤ 1)
    (a : ℝ) :
    (husimi v hv).mean (fun z => |D.value z - a| ^ 2) =
      ‖D.env.mult v - (a:ℂ) • analyze AllMode v‖^2 := by
  apply Complex.ofReal_injective
  rw [Law.mean,← integral_complex_ofReal,Complex.ofReal_pow]
  change _ = (RCLike.ofReal ‖D.env.mult v - (a:ℂ) • analyze AllMode v‖ : ℂ)^2
  rw [← inner_self_eq_norm_sq_to_K,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (D.env.mult v) ((a:ℂ) • analyze AllMode v),
    Lp.coeFn_smul (a:ℂ) (analyze AllMode v),D.env.mult_ae v] with z hz hz' hz''
  rw [hz,Pi.sub_apply,hz'',hz']
  change ((|D.value z - a| ^ 2 * ‖analyze AllMode v z‖^2:ℝ):ℂ) =
    ⟪(D.value z:ℂ) * analyze AllMode v z - (a:ℂ) * analyze AllMode v z,
     (D.value z:ℂ) * analyze AllMode v z - (a:ℂ) * analyze AllMode v z⟫_ℂ
  rw [← sub_mul,← Complex.ofReal_sub,inner_self_eq_norm_sq_to_K,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,← mul_pow]
  exact Complex.ofReal_pow _ _

theorem moment_error (D : Detector) {v : ↥AntiWick.Infinite.neutral} (hv : ‖v‖ = 1) (a : ℝ) :
    (husimi v.val hv.le).mean (fun z => |D.value z - a|^2) ≤
      (‖D.toProbe.residual v.val‖ + ‖D.act v - (a:ℂ) • v‖) ^ 2 := by
  rw [observable_square D.toProbe]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (analyze AllMode (D.op v.val)) _).trans
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  exact le_rfl

#print axioms sensor_noise
#print axioms observable_square
#print axioms moment_error

end ADM.Quantum.TorusAtlas.Stripe
