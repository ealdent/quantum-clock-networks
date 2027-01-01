import Clock
import Mixed

/- What can keep changing in an exact time. Contents that thin out like s^(-a)
   turn by the phase of the time with q + a in place of q. -/
namespace Ticks
open Filter Topology Complex Clock

/-- **Contents that thin out like s^(-a) keep turning for ever exactly if
    q + a ≤ 1.** For matter at rest a is zero, and for waves and light in three
    dimensions it is 2/3. -/
theorem goes_on {k q a : ℝ} (k0 : 0 < k) : (∀ s : ℝ, 0 < s → HasDerivAt (time k (q + a)) (s ^ (-a) * (s ^ (-q) / (2 * k))) s) ∧ (Tendsto (time k (q + a)) atTop atTop ↔ q + a ≤ 1) :=
  ⟨fun s h => (time_deriv k0 h).congr_deriv (by rw [show -(q + a) = -a + -q by ring, Real.rpow_add h]; ring), for_ever k0⟩

/-- **In three dimensions matter at rest has an exact time in just those
    universes in which waves stop.** The left side is the law of sharing for
    matter with matter. On the right the phase of the waves stays finite. -/
theorem either {k q : ℝ} (k0 : 0 < k) : 1 < 3 * q + 0 + 0 ↔ ¬ Tendsto (time k (q + 2 / 3)) atTop atTop := by
  rw [(goes_on k0).2]
  exact ⟨fun h c => by linarith, fun h => by linarith [not_le.mp h]⟩

/-- **Contents of one kind can have an exact time that never ends** exactly if
    (1 - 2a)/3 < q ≤ 1 - a. For matter at rest this is 1/3 < q ≤ 1, and for waves
    and light -1/9 < q ≤ 1/3. The two ranges do not overlap. -/
theorem window {k q a : ℝ} (k0 : 0 < k) : (1 < 3 * q + a + a ∧ Tendsto (time k (q + a)) atTop atTop) ↔ (1 - 2 * a) / 3 < q ∧ q ≤ 1 - a := by
  rw [(goes_on k0).2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem apart (q : ℝ) : ¬ ((1 - 2 * 0) / 3 < q ∧ q ≤ 1 - 0 ∧ (1 - 2 * (2 / 3)) / 3 < q ∧ q ≤ 1 - 2 / 3) := by
  rintro ⟨h1, -, -, h2⟩; linarith

/-- **Waves in a space with negative curvature.** If the curvature drives the
    expansion, the background energy is k² s^(2/3). Then waves have an exact time,
    and it never ends. This is the last case in which they keep turning. -/
theorem curved {k : ℝ} (k0 : 0 < k) : 1 < 3 * (1 / 3 : ℝ) + 2 / 3 + 2 / 3 ∧ Tendsto (time k (1 / 3 + 2 / 3)) atTop atTop :=
  (window k0).mpr (by norm_num)

/-- **Waves alone.** If gravitational waves themselves drive the expansion, the
    background energy is k² s^(-2/3). Then two kinds of waves share no exact time,
    not even with a separate phase for each. -/
theorem waves_alone {k A B : ℝ} (k0 : 0 < k) (hA : 0 < A) (hB : 0 < B) {f₀ f₁ f₂ f₃ : ℝ → ℂ} {u₀ u₁ u₂ u₃ : ℂ} (n0 : u₀ ≠ 0) (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (w0 : Tendsto (fun s => (Real.sqrt (Thin.pace k (-1 / 3) 0 (2 / 3) 0 (2 / 3) s) : ℂ) * f₀ s - exp (-(I * Thin.phase k (-1 / 3) 0 (2 / 3) 0 (2 / 3) s)) * u₀) atTop (𝓝 0))
    (w1 : Tendsto (fun s => (Real.sqrt (Thin.pace k (-1 / 3) A (2 / 3) 0 (2 / 3) s) : ℂ) * f₁ s - exp (-(I * Thin.phase k (-1 / 3) A (2 / 3) 0 (2 / 3) s)) * u₁) atTop (𝓝 0))
    (w2 : Tendsto (fun s => (Real.sqrt (Thin.pace k (-1 / 3) 0 (2 / 3) B (2 / 3) s) : ℂ) * f₂ s - exp (-(I * Thin.phase k (-1 / 3) 0 (2 / 3) B (2 / 3) s)) * u₂) atTop (𝓝 0))
    (w3 : Tendsto (fun s => (Real.sqrt (Thin.pace k (-1 / 3) A (2 / 3) B (2 / 3) s) : ℂ) * f₃ s - exp (-(I * Thin.phase k (-1 / 3) A (2 / 3) B (2 / 3) s)) * u₃) atTop (𝓝 0)) :
    ¬ ∃ (h : ℝ → ℂ) (α β : ℝ → ℝ) (c₀ c₁ c₂ c₃ : ℂ), c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ Tendsto (fun s => h s * f₀ s - c₀) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₁ s - exp (-(I * α s)) * c₁) atTop (𝓝 0) ∧ Tendsto (fun s => h s * f₂ s - exp (-(I * β s)) * c₂) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₃ s - exp (-(I * (α s + β s : ℝ))) * c₃) atTop (𝓝 0) :=
  Mixed.apart k0 hA hB (by norm_num) (by norm_num) (by norm_num) n0 n1 n2 n3 w0 w1 w2 w3

#print axioms goes_on
#print axioms either
#print axioms window
#print axioms apart
#print axioms curved
#print axioms waves_alone
end Ticks
