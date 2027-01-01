import SlicePointerMetric

/-! # A distinguishable ancilla bias for every pair of unequal times -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Quantum Filter Set
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (meter speed speed_pos)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open Sharp.Free (path)
open TorusUnitary (Path)
open NeutralPoint (gain gain_pos)
open LocalForm (metric metric_self)
open Restart (atSlice Near)
variable {s c a p ε T h r t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

theorem point_eq (h r : ℝ) (x : X) :
    NeutralPoint.evolved β ρ w h r x 0 1 = LocalForm.metric β ρ w h r := by
  apply (smul_right_injective _ (show (gain s a r : ℂ) ≠ 0 by exact_mod_cast (gain_pos s r w.pos).ne'))
  exact (NeutralPoint.evolved_entry_eq β ρ w h r x).trans
    (NeutralPoint.evolved_entry_eq β ρ w h r 0).symm

theorem signal_point (h r t : ℝ) (x y : X) (v : ↥neutral) :
    let A := NeutralPoint.evolved β ρ w h r x 0 1
    let B := NeutralPoint.evolved β ρ w h t y 0 1
    let input := (path β ρ w h).U h⁻¹ 0 r v
    ((gain s a r * gain s a t : ℝ) : ℂ) * ⟪v,(A*B-B*A) v⟫_ℂ =
      (2:ℂ) * Complex.I * (signal β ρ w h r t input : ℂ) := by
  dsimp only
  rw [point_eq,point_eq]
  exact signal_metric β ρ w h r t v

/-- Unitary control of commuting reduced readings would always yield an unbiased bit. -/
theorem fair (h r t : ℝ) (hc : Commute (LocalForm.metric β ρ w h r)
    (LocalForm.metric β ρ w h t)) {x : ↥neutral} (hx : ‖x‖ = 1) :
    port β ρ w h r t x = 1/2 := by
  have he := signal_norm β ρ w h r t ((path β ρ w h).U h⁻¹ r 0 x)
  dsimp only at he
  rw [hc.eq,sub_self,zero_apply,inner_zero_right,norm_zero,mul_zero,Path.U_inverse] at he
  have hS : signal β ρ w h r t x = 0 := abs_eq_zero.mp (by linarith)
  linarith only [hS,(port_law β ρ w h r t hx).2]

/-- A response lower bound gives a port bias on a normalized physical input. -/
theorem witness {C D : ℝ}
    (g : Reduction.Response (fun t x => NeutralPoint.evolved β ρ w h t x 0 1) C D)
    (hr : |r| ≤ D) (ht : |t| ≤ D) (hne : r ≠ t) :
    ∃ x : ↥neutral, ‖x‖ = 1 ∧
      gain s a r * gain s a t * (C * |t-r|) / 4 < |signal β ρ w h r t x| := by
  have hd := mul_pos g.pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  have hg := g.lower r t hr ht 0 0
  rw [point_eq,point_eq] at hg
  obtain ⟨v,hv,hv'⟩ := Reduction.unit_test (metric_self β ρ w h r) (metric_self β ρ w h t)
    (half_pos hd).le ((half_lt_self hd).trans_le hg)
  refine ⟨(path β ρ w h).U h⁻¹ 0 r v,by rw [Path.U_norm,hv],?_⟩
  have he := signal_norm β ρ w h r t v
  dsimp only at he
  linarith only [he,mul_lt_mul_of_pos_left hv' (mul_pos (gain_pos s r w.pos) (gain_pos s t w.pos))]

/-- Common interval and threshold for the whole two-time square, excluding its diagonal. -/
theorem observable (hb : WaveBounds u a) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ,
      |r| ≤ D → |t| ≤ D → r ≠ t → ∃ x : ↥neutral, ‖x‖ = 1 ∧
        gain s a r * gain s a t * (C * h * |t-r|) / 4 < |signal β ρ w h r t x| := by
  obtain ⟨C,D,hC,hD,hg⟩ := Reduction.response w hb β ρ
  exact ⟨C,D,hC,hD,hg.mono fun _ g _ _ hr ht hne => witness β ρ w g hr ht hne⟩

#print axioms signal_point
#print axioms fair
#print axioms witness
#print axioms observable
end ADM.Slice.Pointer
