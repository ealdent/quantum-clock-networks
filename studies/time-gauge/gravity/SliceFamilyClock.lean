import SliceFamilyField
import SliceSignalPacket

/-! # One fixed linear contraction of the moving common-frame spatial metric -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Signal (segment ruler mix rate)
open Pair Shift
open scoped BoundedContinuousFunction

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5} {γ : ℝ → Quantum.TorusAtlas.State}
variable (q : Launch u a j p T ε γ) (b : Gauge u)

def clockSymbol (u : Atlas s c) (a T : ℝ) (γ : ℝ → Quantum.TorusAtlas.State)
    (j : Fin 5) (r : ℝ) : ℝ :=
  Signal.size s T (cut T r) * (1 + Signal.value u a T γ j (cut T r))

include q in
theorem clock_mix (x : X) (r : ℝ) :
    clockSymbol u a T γ j r = mix b γ T x (ruler a j) (cut T r) :=
  (Signal.mix_ruler q b x _).symm

include b q in
theorem clock_cont : Continuous (clockSymbol u a T γ j) := by
  rw [show clockSymbol u a T γ j = mix b γ T 0 (ruler a j) ∘ cut T from
    funext (clock_mix q b 0)]
  exact (Signal.mix_cont q b 0 (ruler a j)).comp (cut_smooth q.duration).continuous

include b q in
theorem clock_bound : ∃ C : ℝ, ∀ r, |clockSymbol u a T γ j r| ≤ C := by
  obtain ⟨C,h⟩ := Signal.mix_bound q b 0 (ruler a j)
  exact ⟨C, fun r => by rw [clock_mix q b 0]; exact h _⟩

/-- A single time-independent, bounded, real detector translated by the shift unitary. -/
def clock (t : ℝ) : Op H :=
  Shift.view t (clockSymbol u a T γ j) (clock_cont q b) (clock_bound q b)

theorem clock_self (t : ℝ) : IsSelfAdjoint (clock q b t) :=
  Shift.view_selfAdjoint _ _ _ _

theorem clock_eq (ht : |t| ≤ T/2) (x : X) :
    clock q b t = ∑ i : I, ∑ k : I, ruler a j i k •
      tensor b (segment q) q.duration t x (some i) (some k) := by
  simp only [clock,tensor_view b (segment q) q.duration ht,Shift.view_multiplier,← Complex.coe_smul,
    ← map_smul,← map_sum]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro η
  simp [translated_apply,realSymbol_apply,clock_mix q b x,mix,cov,
    BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]

theorem clock_fits (ht : |t| ≤ T/2) :
    Fits (spacetime b (segment q) q.duration) (tensor b (segment q) q.duration) t
      (clock q b t) := by
  refine ⟨spacetime_inverse _ _ _ _,⟨_,spacetime_graph _ _ _ (parameter q.duration 0) _⟩,
    Fiber.realized_constant ?_⟩
  intro x _ B h
  rw [clock_eq q b ht x]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun k _ =>
    (h (.inr (some i,some k))).smul_left (ruler a j i k)

include q b in
theorem clock_rate (hr : |r| ≤ T/2) (ht : |t| ≤ T/2) (hrt : r ≤ t) :
    rate u a T j p * (t-r) ≤ clockSymbol u a T γ j t - clockSymbol u a T γ j r := by
  rw [clock_mix q b 0,clock_mix q b 0,cut_eq q.duration hr,cut_eq q.duration ht]
  exact Signal.mix_rate q b 0 (hr.trans (half_le_self q.duration.le))
    (ht.trans (half_le_self q.duration.le)) hrt

theorem clock_gap (hr : |r| ≤ T/2) (ht : |t| ≤ T/2) (hrt : r ≤ t) :
    rate u a T j p * (t-r) ≤ ‖clock q b t - clock q b r‖ :=
  (clock_rate q b hr ht hrt).trans ((le_abs_self _).trans (Signal.view_lower _ _ _ r t))

theorem clock_ne (hr : |r| ≤ T/2) (ht : |t| ≤ T/2) (hrt : r < t) :
    clock q b r ≠ clock q b t := by
  intro he
  have h := (mul_pos (Signal.rate_pos q) (sub_pos.mpr hrt)).trans_le (clock_gap q b hr ht hrt.le)
  rw [he,sub_self,norm_zero] at h
  exact lt_irrefl _ h

theorem component_ne (x : X) (hr : |r| ≤ T/2) (ht : |t| ≤ T/2) (hrt : r < t) :
    ∃ i k : I, tensor b (segment q) q.duration r x (some i) (some k) ≠
      tensor b (segment q) q.duration t x (some i) (some k) := by
  by_contra! h
  apply clock_ne q b hr ht hrt
  rw [clock_eq q b hr x,clock_eq q b ht x]
  simp only [h]

theorem clock_packet {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T/2 →
      ‖clock q b t (packet n) -
        (Real.exp (2 * (s + t)) * (1 + Quantum.Motion.Readout.pointer u a γ j t) : ℝ) •
          packet n‖ ≤ δ := by
  filter_upwards [packet_uniform _ (clock_cont q b) (clock_bound q b)
    (isCompact_Icc (a := -(T/2)) (b := T/2)) hδ] with n hn t ht
  have he := ht.trans (half_le_self q.duration.le)
  specialize hn t (abs_le.mp ht)
  rw [clockSymbol,cut_eq q.duration ht,Signal.size,Fiber.clipped_eq he,Signal.value_at he,
    Complex.coe_smul] at hn
  exact hn

#print axioms clock_self
#print axioms clock_eq
#print axioms clock_fits
#print axioms clock_gap
#print axioms clock_ne
#print axioms component_ne
#print axioms clock_packet

end ADM.Slice.Family
