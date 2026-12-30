import TorusStripeReadUniform

/-! # Separation of physical rays from one common calibrated detector -/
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

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {B : ℝ → Detector} {L : ℝ} {τ η : ℝ → ℝ} {v : ↥AntiWick.Infinite.neutral}

theorem overlap_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {v w : E}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (x y : ℝ) :
    |y-x| * ‖⟪v,w⟫_ℂ‖ ≤ ‖A v - (x:ℂ) • v‖ + ‖A w - (y:ℂ) • w‖ := by
  have he : ((y-x:ℝ):ℂ) * ⟪v,w⟫_ℂ =
      ⟪A v - (x:ℂ) • v,w⟫_ℂ - ⟪v,A w - (y:ℂ) • w⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      show ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ from hA.isSymmetric v w,Complex.conj_ofReal,Complex.ofReal_sub]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he]
  refine (norm_sub_le _ _).trans ?_
  exact add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [hw,mul_one]))
    ((norm_inner_le_norm _ _).trans_eq (by rw [hv,one_mul]))

/-- Distinct rescaled times yield asymptotically orthogonal physical rays.
The same detector is used at both times. -/
theorem Schedule.separated (q : Schedule β ρ w ψ L B τ η) (hL : 0 < L)
    (hl : Localized α ψ) {x y : ℝ} (hne : x ≠ y) :
    Tendsto (fun h => ⟪packetState β ρ w ψ h (τ h*x),
      packetState β ρ w ψ h (τ h*y)⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have ht (z : ℝ) : Tendsto (fun h => result β ρ w ψ B L τ h z) (𝓝[>] 0) (𝓝 0) :=
    (q.uniform_result hL |z|).tendsto_at (show z ∈ Set.Icc (-|z|) |z| from abs_le.mp le_rfl)
  have he := ((ht x).add (ht y)).div_const |y-x|
  rw [zero_add,zero_div] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hv := packetState_norm (β:=β) (ρ:=ρ) (w:=w) (α:=fun _ => α) hl (show 0 < h from hh)
  rw [le_div_iff₀ hp,mul_comm]
  exact overlap_bound (instrument_selfAdjoint β B L τ h) (hv _) (hv _) x y

#print axioms overlap_bound
#print axioms Schedule.separated

end ADM.Quantum.TorusAtlas.Stripe
