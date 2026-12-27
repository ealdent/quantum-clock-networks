import Formal.ClockLampDirectionRecover

/-!
Fourteen exact contrast values determine both the direction
and the real origin. The origin assertion uses exact data and
has no uniform stability over the real line.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def record (α β : ℂ) (a h t : ℝ) (f : Bool) (k : ℕ) :=
  reading α β a t f (k*h)

theorem form (o : Setting α β) (a h t : ℝ) (f : Bool) :
    (fun i => (record α β a h t f i:ℂ)) = grid lines (frequency a) h (data α β a t f) :=
  funext fun _ => series o _ _ _ _

theorem exact_lines (o : Setting α β) {u : ℝ} {f g : Bool} (p : Resolved a h)
    (e : ∀ i < 14, record α β a h t f i = record α β a h u g i) :
    ∀ j ∈ lines, data α β a t f j = data α β a u g j := by
  intro j l
  obtain ⟨L,K,_,m,d⟩ := recover p l
  have w := m (fun i => (record α β a h t f i:ℂ)) (fun i => (record α β a h u g i:ℂ))
    0 (fun i b => by simp [e i b])
  rw [form o,form o,d,d,mul_zero] at w
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm w (norm_nonneg _)))

theorem same_direction (o : Setting α β) {u : ℝ} {f g : Bool}
    (d : ∀ j ∈ lines, data α β a t f j = data α β a u g j) : f = g := by
  have r : triangle (data α β a t f) = triangle (data α β a u g) := by
    rw [triangle,triangle,d _ (by decide),d _ (by decide),d _ (by decide)]
  rw [oriented o,oriented o] at r
  have w : triangle (line α β) ≠ -triangle (line α β) := by
    intro b
    apply survives o
    linear_combination b / 2
  cases f <;> cases g
  · rfl
  · exact (w r.symm).elim
  · exact (w r).elim
  rfl

theorem identify (C : Calibrated α β a) {u : ℝ} {f g : Bool} (p : Resolved a h)
    (e : ∀ i < 14, record α β a h t f i = record α β a h u g i) : f = g ∧ t = u := by
  have d := exact_lines C.toSetting p e
  have b := same_direction C.toSetting d
  subst g
  have v (s : ℝ) : reading α β a t f s = reading α β a u f s := by
    apply Complex.ofReal_injective
    rw [series C.toSetting,series C.toSetting]
    exact sum_congr rfl fun i w => by rw [d i w]
  refine ⟨rfl,?_⟩
  apply C.distinguish
  funext s
  cases f
  · simpa [reading] using v (-s)
  exact v s

end ClockNetwork.LampDirection
