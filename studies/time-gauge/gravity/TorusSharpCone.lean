import TorusSharpConeMetric
import TorusSharpConeGrowth
import TorusSharpConeWitness

/-! # Fixed and variable trace obstructions on the physical finite-particle domain -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Cone
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- Real diagonal data are enough. No commutation or even linearity of the
    individual components in the state is required. -/
theorem uniform_gap (i k : Fin 5) {r : ℝ} (hr : r ≠ 0) (G : D → Tensor ℝ)
    (hp : ∀ x, ‖j x‖ = 1 → Positive (G x))
    {B : ℝ} (ht : ∀ x, ‖j x‖ = 1 → diag (G x) ≤ B) (C : ℝ) :
    ∃ μ, let x := adjacent k μ 1
         ‖j x‖ = 1 ∧ C < |r * quad (Q k) x - pair (direction i) (G x)| := by
  have hr' := abs_pos.mpr hr
  obtain ⟨μ,hμ⟩ := adjacent_large k ((C + radius i * B) / |r|)
  obtain ⟨hu,hl⟩ := hμ 1 (by norm_num)
  rw [one_mul] at hl
  let x := adjacent k μ 1
  have h₁ : C + radius i * B < |r * quad (Q k) x| := by
    rw [abs_mul,mul_comm |r|]
    exact ((div_lt_iff₀ hr').mp hl).trans_le
      (mul_le_mul_of_nonneg_right (le_abs_self _) hr'.le)
  have h₂ := ((hp x hu).bound i).trans
    (mul_le_mul_of_nonneg_left (ht x hu) (radius_pos i).le)
  exact ⟨μ,hu,lt_of_lt_of_le (by linarith only [h₁,h₂])
    (abs_sub_abs_le_abs_sub (r * quad (Q k) x) (pair (direction i) (G x)))⟩

/-- A general (possibly unbounded) sesquilinear form on the physical core. -/
abbrev Component := D →ₛₗ[starRingEnd ℂ] D →ₗ[ℂ] ℂ

def observed (F : Tensor Component) (x : D) : Tensor ℝ := fun i k => (F i k x x).re

/-- A metric evaluated on a physical state has nonnegative response along any
    real spatial direction. This uses only diagonal expectations on the core. -/
def MetricForms (F : Tensor Component) : Prop := ∀ x, Positive (observed F x)

/-- The normalized scale condition is trace = 3 times the Hilbert form.
    Allow arbitrary different directions for the marked component and the oscillator. -/
theorem fixed_trace (i k : Fin 5) {r : ℝ} (hr : r ≠ 0) (F : Tensor Component)
    (hp : MetricForms F) (ht : ∀ x, diag (observed F x) = 3 * ‖j x‖ ^ 2)
    (hm : ∀ x, pair (direction i) (observed F x) = r * quad (Q k) x) : False := by
  obtain ⟨μ,_,hg⟩ := uniform_gap i k hr (observed F) (fun x _ => hp x)
    (B := 3) (fun x hx => by simp [ht,hx]) 0
  rw [hm,sub_self,abs_zero] at hg
  exact lt_irrefl _ hg

/-- On the ambient physical Hilbert space it already suffices to check the
    metric inequalities on the dense core j(D). -/
abbrev HilbertComponent := ↥neutral →ₛₗ[starRingEnd ℂ] ↥neutral →ₗ[ℂ] ℂ

def onCore (F : Tensor HilbertComponent) (x : D) : Tensor ℝ :=
  fun i k => (F i k (j x) (j x)).re

theorem physical_gap (i k : Fin 5) {r : ℝ} (hr : r ≠ 0) (F : Tensor HilbertComponent)
    (hp : ∀ x, Positive (onCore F x)) (ht : ∀ x, diag (onCore F x) = 3 * ‖j x‖ ^ 2)
    (C : ℝ) : ∃ x, ‖j x‖ = 1 ∧
      C < |r * (⟪j x,j (Q k x)⟫_ℂ).re - pair (direction i) (onCore F x)| := by
  obtain ⟨μ,hu,hg⟩ := uniform_gap i k hr (onCore F) (fun x _ => hp x)
    (B := 3) (fun x hx => by simp [ht,hx]) C
  exact ⟨adjacent k μ 1,hu,hg⟩

/-- The trace/3 may vary without a uniform bound. A symmetric core endomorphism
    S commuting with just the measured Q cannot supply a nonzero such scale,
    even up to a uniformly bounded error measured in units of that scale. -/
theorem variable_zero (i k : Fin 5) {r : ℝ} (hr : r ≠ 0) (G : D → Tensor ℝ)
    (hp : ∀ x, Positive (G x)) (S : Op D) (hs : NormalField.Sym j S)
    (hc : S * Q k = Q k * S) (ht : ∀ x, diag (G x) = 3 * quad S x)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x, |r * quad (S * Q k) x - pair (direction i) (G x)| ≤ C * quad S x) :
    S = 0 := by
  have hn (x : D) : 0 ≤ quad S x := by linarith [(hp x).trace,ht x]
  have hk : 0 < (C + 3 * radius i) / |r| :=
    div_pos (add_pos_of_nonneg_of_pos hC (mul_pos (by norm_num) (radius_pos i))) (abs_pos.mpr hr)
  apply dominated_zero hs hn hc hk
  intro x
  have h₁ := (hp x).bound i
  rw [ht] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (r * quad (S * Q k) x) (pair (direction i) (G x))
  rw [abs_mul] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr hr)]
  linarith only [h₁,h₂,hm x]

theorem variable_trace (i k : Fin 5) {r : ℝ} (hr : r ≠ 0) (F : Tensor Component)
    (hp : MetricForms F) (S : Op D) (hs : NormalField.Sym j S)
    (hc : S * Q k = Q k * S) (ht : ∀ x, diag (observed F x) = 3 * quad S x)
    (hm : ∀ x, pair (direction i) (observed F x) = r * quad (S * Q k) x) :
    S = 0 :=
  variable_zero i k hr (observed F) hp S hs hc ht (le_refl 0) (fun x => by simp [hm])

#print axioms uniform_gap
#print axioms physical_gap
#print axioms fixed_trace
#print axioms variable_zero
#print axioms variable_trace

end ADM.Quantum.Sharp.Free.Cone
