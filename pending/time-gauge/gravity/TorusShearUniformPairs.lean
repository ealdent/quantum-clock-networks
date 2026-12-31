import TorusShearUniformProtocol

/-! # The difference between a hidden sign shared across a pair and a fresh sign -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Pair.Sample (ev ev_eq)
open Successive (fork)

private theorem norm_exchange (j : Fin 5) (x : ↥neutral)
    (A : ↥neutral →L[ℂ] Synthesis.Port) :
    (‖A (mixer (mirror j) x)‖^2 + ‖A (mixer (mirror j) (mirror j x))‖^2)/2 =
    (‖A x‖^2 + ‖A (mirror j x)‖^2)/2 := by
  have h (y : ↥neutral) : ev y (A.adjoint.comp A) = ‖A y‖^2 := by
    rw [ev_eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) (A y)
  simpa only [h] using random_orientation j x (A.adjoint.comp A)

theorem parity_marginal (D : Synthesis.Device) (j : Fin 5) (x : ↥neutral) :
    (coherent D j x + coherent D j (mirror j x))/2 = mixture D j x (1/2) := by
  let A := fork (optic j) 0
  have h := norm_exchange j x (A.comp (D.comp Synthesis.start.toContinuousLinearMap))
  have k := norm_exchange j x (A.comp Synthesis.start.toContinuousLinearMap)
  simp only [A,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap] at h k
  simp only [coherent,mixture,blend,score_eq]
  linarith only [h,k]

/-- Probability of agreement for two conditionally independent bits. -/
def agree (x y : ℝ) := x*y+(1-x)*(1-y)

/-- The two single-shot laws match exactly. If the fair sign is drawn once
for the pair, the extra agreement over independent dephasing is the doubled
variance of the conditional yes probability. -/
theorem pair_contrast {D : Synthesis.Device} {x : ↥neutral}
    (h : Recoil D j x δ) (hδ : 0 ≤ δ) :
    let A := coherent D j x
    let B := coherent D j (mirror j x)
    let Q := mixture D j x (1/2)
    (A+B)/2 = Q ∧
    δ^2/32 < (agree A A + agree B B)/2 - agree Q Q := by
  have e := parity_marginal D j x
  refine ⟨e,?_⟩
  have hh : δ/8 < |coherent D j x - mixture D j x (1/2)| :=
    h.after _ (by constructor <;> norm_num)
  have hs := pow_lt_pow_left₀ hh (div_nonneg hδ (by norm_num)) (by decide : 2 ≠ 0)
  rw [sq_abs,← e] at hs
  dsimp only [agree]
  rw [← e]
  linarith only [hs]

/-- Any two independent arm-mixture bits have small correlation about one
half, even if their classical mixture weights differ. -/
theorem Calibrated.classical_pair {D : ℝ → Synthesis.Device} {X : ℝ → ↥neutral} {b : ℝ}
    (q : Calibrated u a j Γ b d T δ D X)
    (hl : b ≤ |p|) (hp : |p| ≤ d) (ht : |t| ≤ T)
    {z z' : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hz' : z' ∈ Icc (0:ℝ) 1) :
    |agree (mixture (D t) j (X p) z) (mixture (D t) j (X p) z') - 1/2| < 2*δ^2 := by
  have H := (q.fringe hl hp ht).2
  have he (a b : ℝ) : agree a b - 1/2 = 2*((a-1/2)*(b-1/2)) := by unfold agree;ring
  rw [he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),sq]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_nonneg_of_pos (H z hz) (H z' hz').le
    (abs_nonneg _) q.accuracy) (by norm_num)

#print axioms parity_marginal
#print axioms pair_contrast
#print axioms Calibrated.classical_pair
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
