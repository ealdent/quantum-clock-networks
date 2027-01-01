import SliceMeterCount

/-! # Separation of every geometric detector on the actual propagated packets -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology InnerProductSpace
open Pair (Block Op)
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Initialized Localized)
open Quantum.Osgood (packetState expect)
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Path E} {Z : Op E} {x : E}

private theorem gap_on_input (A : Path E) (Z Y : Op E) (h t : ℝ) (hx : ‖x‖ = 1) :
    |expect (view A h Z t) x - expect (view A h Y t) x| ≤
      ‖(Z - Y) (A.U h⁻¹ 0 t x)‖ := by
  rw [expect,expect,← Complex.sub_re,← inner_sub_right,← ContinuousLinearMap.sub_apply,
    ← view_sub]
  have hinner := norm_inner_le_norm (𝕜 := ℂ) x (view A h (Z - Y) t x)
  rw [hx,one_mul] at hinner
  refine ((Complex.abs_re_le_norm _).trans hinner).trans_eq ?_
  simpa only [zero_smul,sub_zero] using view_error A h (Z - Y) 0 x t

/-- Geometricity makes the comparison expectation constant between the
two endpoints. The mismatch is visible on the chosen unit input itself. -/
theorem Geometric.packet_distance (hg : Geometric A h Z r t)
    (hh : 0 < h) (hz : IsSelfAdjoint Z) (hx : ‖x‖ = 1) (Y : Op E) :
    |expect (view A h Y t) x - expect (view A h Y r) x| / 2 ≤
        max ‖(Z-Y) (A.U h⁻¹ 0 t x)‖ ‖(Z-Y) (A.U h⁻¹ 0 r x)‖ ∧
      max ‖(Z-Y) (A.U h⁻¹ 0 t x)‖ ‖(Z-Y) (A.U h⁻¹ 0 r x)‖ ≤ ‖Z-Y‖ := by
  constructor
  · have ht := gap_on_input A Z Y h t hx
    rw [hg.endpoints hh hz,abs_sub_comm] at ht
    have hb := (abs_sub_le (expect (view A h Y t) x) (expect (view A h Z r) x)
      (expect (view A h Y r) x)).trans (add_le_add ht (gap_on_input A Z Y h r hx))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_two]
    exact hb.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hu (s : ℝ) : ‖(Z-Y) (A.U h⁻¹ 0 s x)‖ ≤ ‖Z-Y‖ := by
    simpa only [A.U_norm,hx,mul_one] using (Z-Y).le_opNorm (A.U h⁻¹ 0 s x)
  exact max_le (hu t) (hu r)

end General

/-- One h threshold for all ordered or reversed pairs and all competing
geometric detectors. No minimum time separation is imposed. -/
theorem meter_packet_gap (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (hp : Localized (label β ρ γ 0) ψ) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → ∀ Z : Op ↥neutral,
      IsSelfAdjoint Z → Geometric (path β ρ w h) h Z r t →
      let Y := meter a ρ j h
      let x := packetState β ρ w ψ h
      L * |t-r| / 2 ≤ max ‖(Z-Y) (x t)‖ ‖(Z-Y) (x r)‖ ∧
        max ‖(Z-Y) (x t)‖ ‖(Z-Y) (x r)‖ ≤ ‖Z-Y‖ := by
  filter_upwards [self_mem_nhdsWithin,meter_increase q w hb hp hL]
    with h hh he r t hr ht Z hz hg
  let A := path β ρ w h
  let Y := meter a ρ j h
  let e (v : ℝ) := expect (view A h Y v) (ψ h)
  have hd : L * |t-r| ≤ |e t - e r| := by
    rcases le_total r t with hu|hu
    · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (he r t hr ht hu).1.trans (le_abs_self _)
    rw [abs_sub_comm,abs_sub_comm (e t),abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (he t r ht hr hu).1.trans (le_abs_self _)
  have hx := hg.packet_distance hh hz (hp.unit h hh) Y
  rw [U_eq_packet β ρ w hh ψ t,U_eq_packet β ρ w hh ψ r] at hx
  exact ⟨(div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2)).trans hx.1,hx.2⟩

theorem meter_gap (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → ∀ Z : Op ↥neutral,
      IsSelfAdjoint Z → Geometric (path β ρ w h) h Z r t →
        L * |t-r| / 2 ≤ ‖Z - meter a ρ j h‖ := by
  filter_upwards [meter_packet_gap q w hb (q.segment.localized β ρ) hL]
    with h he r t hr ht Z hz hg
  exact le_trans (he r t hr ht Z hz hg).1 (he r t hr ht Z hz hg).2

#print axioms Geometric.packet_distance
#print axioms meter_packet_gap
#print axioms meter_gap

end ADM.Slice
