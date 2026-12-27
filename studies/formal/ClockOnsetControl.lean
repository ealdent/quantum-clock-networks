import Formal.ClockOnsetIsolate

/-!
One separated grid controls the entire real line. The constant accounts for arbitrarily close sampled phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Λ : Finset ℝ} {h : ℝ} {p : ℝ → ℝ}

def conditionNumber (Λ : Finset ℝ) (h : ℝ) :=
  ∑ i ∈ Λ, (2:ℝ)^(Λ.card-1) / sep Λ h i

theorem coefficient (a : Separated Λ h) (c : ℝ → ℂ) (T : ℝ) {ε : ℝ}
    (b : ∀ m < Λ.card, ‖signal Λ id c (point T h m)‖ ≤ ε)
    {i} (u : i ∈ Λ) :
    ‖c i‖ ≤ 2^(Λ.card-1)/sep Λ h i * ε := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (sep_pos a u)]
  have t := isolate (Λ.erase i) id c i (notMem_erase _ _) T h (ε:=ε)
  rw [card_erase_of_mem u,insert_erase u] at t
  have l := card_pos.mpr (show Λ.Nonempty from ⟨i,u⟩)
  exact t (fun m v => b m (by omega))

theorem stable (a : Separated Λ h) (w : Limited Λ p) (T : ℝ) {ε : ℝ}
    (b : ∀ m < Λ.card, |p (point T h m)| ≤ ε) (t : ℝ) :
    |p t| ≤ conditionNumber Λ h * ε := by
  obtain ⟨c,f⟩ := w
  have r (s : ℝ) : |p s| = ‖signal Λ id c s‖ := by
    rw [← f,Complex.norm_real,Real.norm_eq_abs]
  rw [r,signal,conditionNumber,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i u => ?_)
  rw [norm_mul,mod_one,mul_one]
  exact coefficient a c T (fun m v => (r _).symm.trans_le (b m v)) u

theorem determining (a : Separated Λ h) (T : ℝ) {q : ℝ → ℝ}
    (w : Limited Λ p) (v : Limited Λ q)
    (b : ∀ m < Λ.card, p (point T h m) = q (point T h m)) : p = q := by
  funext t
  have l := stable a (w.sub v) T (ε:=0) (fun m z => by simp [b m z]) t
  simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using l

end ClockNetwork.Onset
