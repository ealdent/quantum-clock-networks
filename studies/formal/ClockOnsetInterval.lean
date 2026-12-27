import Formal.ClockOnsetSamples

/-!
Put the first k samples inside an observed interval and a later
index at an arbitrary query. The step may run in either direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Y : Type} {ω : Y → ℝ} {c : Y → ℂ}

theorem query (k : ℕ) (x y t : ℝ) (j : x < y) :
    ∃ (T h : ℝ) (n : ℕ), point T h n = t ∧
      ∀ m < k, point T h m ∈ Set.Icc x y := by
  let T := (x+y)/2
  let r := (y-x)/2
  have p : 0 < r := by unfold r; linarith
  obtain ⟨n,u⟩ := exists_nat_gt ((k:ℝ)*|t-T|/r)
  have a : (0:ℝ) < n := lt_of_le_of_lt (by positivity) u
  refine ⟨T,(t-T)/n,n,?_,?_⟩
  · unfold point
    rw [mul_div_cancel₀ _ a.ne']
    ring
  intro m d
  have b : (m:ℝ)*|t-T| ≤ k*|t-T| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast d.le) (abs_nonneg _)
  have c : |(m:ℝ)*((t-T)/n)| ≤ r := by
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg m),abs_of_pos a,
      ← mul_div_assoc,div_le_iff₀ a,mul_comm r]
    exact b.trans ((div_lt_iff₀ p).mp u).le
  rw [abs_le] at c
  unfold point
  constructor <;> unfold T r at * <;> linarith

theorem extrapolate (S : Finset Y) (ω : Y → ℝ) (c : Y → ℂ) {x y : ℝ} (j : x < y)
    {ε : ℝ} (b : ∀ s ∈ Set.Icc x y, ‖signal S ω c s‖ ≤ ε) (t : ℝ) :
    ∃ n : ℕ, ‖signal S ω c t‖ ≤ gain S.card n * ε := by
  obtain ⟨T,h,n,r,p⟩ := query S.card x y t j
  exact ⟨n,r ▸ samples S ω c T h (fun m d => b _ (p m d)) n⟩

theorem vanish (S : Finset Y) (ω : Y → ℝ) (c : Y → ℂ) {x y : ℝ} (j : x < y)
    (b : ∀ s ∈ Set.Icc x y, signal S ω c s = 0) (t : ℝ) : signal S ω c t = 0 := by
  obtain ⟨n,h⟩ := extrapolate S ω c j (ε:=0) (fun s v => by rw [b s v,norm_zero]) t
  simpa using h

end ClockNetwork.Onset
