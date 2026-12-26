import Formal.ClockMonitorFull

/-!
The pairwise inequalities characterize the entire
achievable table of yes probabilities. One and the same
diagonal effect works for every source replacement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (G : Operator (X × X)) (free : L.free = Witness.joined G 0)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)
variable (r : Y → ℂ) (h : weight r = 1) (b : ℝ) (z : 0 ≤ b)
variable (f : Bool → ZMod d → ℝ)

include h in
theorem read_table : chance (meter f Y) r = f := by
  funext c j
  have a : meter f Y c (packet j r) = (f c j:ℂ) • packet j r := by
    funext i
    rw [meter,paint_at,Pi.smul_apply,smul_eq_mul]
    by_cases v : j = i.1
    · rw [v]
    simp [packet,product,Meter.ket,v]
  rw [chance,mean,a,Selection.dot_scale_r,dot_self,packet_mass r h,Complex.ofReal_one,mul_one,
    Complex.ofReal_re]

theorem meter_effect (g : ∀ c i, f c i ∈ Set.Icc (0:ℝ) 1) (c : Bool) :
    Effect (meter f Y c) := paint_effect _ (fun _ => g c _)

include free h z hφ hψ in
theorem tables :
    (∃ M : Test d Y, (∀ c, Effect (M c)) ∧ safe L M φ ψ b ∧ chance M r = f) ↔
      (∀ c i, f c i ∈ Set.Icc (0:ℝ) 1) ∧ close f b := by
  constructor
  · rintro ⟨M,e,a,rfl⟩
    exact ⟨range M r e h,necessary L M r φ ψ hφ hψ h e b z a⟩
  rintro ⟨g,k⟩
  exact ⟨meter f Y,meter_effect _ g,sufficient f b k L G free φ ψ,read_table r h f⟩

include free h z hφ hψ in
theorem iff_diagonal (g : ∀ c i, f c i ∈ Set.Icc (0:ℝ) 1) :
    safe L (meter f Y) φ ψ b ↔ close f b := by
  refine ⟨fun a => ?_,fun k => sufficient f b k L G free φ ψ⟩
  simpa only [read_table r h] using
    necessary L (meter f Y) r φ ψ hφ hψ h (meter_effect f g) b z a

end ClockNetwork.Monitor
