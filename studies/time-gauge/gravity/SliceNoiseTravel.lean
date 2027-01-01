import SliceNoise
import SliceRate
import SliceTravelBase

/-! # A finite-interval dilation cost for a moving Heisenberg reading -/
noncomputable section
namespace ADM.Slice
open Set MeasureTheory
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

universe u

section
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- On a closed interval a norm-continuous velocity eliminates the
exceptional times, including at both endpoints. -/
theorem Fits.closedNoise {r t : ℝ} (hrt : r < t)
    {G : Pair.Field F} {g : ℝ → X → Pair.Block F} {Y v : ℝ → Pair.Op F}
    (hf : ∀ᵐ s ∂volume.restrict (Ioo r t), Fits G g s (Y s))
    (hd : ∀ s ∈ Icc r t, HasDerivAt Y (v s) s)
    (hv : ContinuousOn v (Icc r t)) {s : ℝ} (hs : s ∈ Icc r t)
    (hY : IsSelfAdjoint (Y s)) (hV : IsSelfAdjoint (v s))
    (J : E →ₗᵢ[ℂ] F) :
    HasDerivAt (fun u => compress J (Y u)) (compress J (v s)) s ∧
    NoiseBounds J (Y s) (v s) :=
  ⟨compress_deriv J (hd s hs),
   noise_bounds J hY hV (Fits.closedRate (G:=G) (g:=g) hrt hf hd hv s hs)⟩

/-- Exact readout trades commutator size against the two excess second moments. -/
theorem NoiseBounds.cost {J : E →ₗᵢ[ℂ] F} {A B : Pair.Op F}
    (h : NoiseBounds J A B) {X W : Pair.Op E}
    (hx : compress J A = X) (hw : compress J B = W)
    {d : ℝ} (hd : 0 ≤ d) (hm : d ≤ ‖X * W - W * X‖) :
    d^2 ≤ 4 * ‖intrinsic J A‖ * ‖intrinsic J B‖ := by
  subst X W
  exact (pow_le_pow_left₀ hd hm 2).trans h.square
end

/-- The Hamiltonian and the target alone determine the witness time.
Every regular dilation fitting almost everywhere must pay the displayed
cost there, even when the small-space readout or its rate is approximate. -/
theorem travel_noise {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Path E) {h C r t L : ℝ} {X₀ : Pair.Op E}
    (hh : 0 < h) (hx : IsSelfAdjoint X₀) (hC : 0 < C) (hc : ∀ z, ‖A.H z‖ ≤ C)
    (hL : 0 ≤ L) (hrt : r < t)
    (hm : L * |t-r| ≤ ‖view A h X₀ t - view A h X₀ r‖) :
    ∃ s ∈ Icc r t, ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] {G : Pair.Field F} {g : ℝ → X → Pair.Block F}
      {Y v : ℝ → Pair.Op F},
      (∀ᵐ y ∂volume.restrict (Ioo r t), Fits G g y (Y y)) →
      (∀ y ∈ Icc r t, HasDerivAt Y (v y) y) → ContinuousOn v (Icc r t) →
      IsSelfAdjoint (Y s) → IsSelfAdjoint (v s) → ∀ J : E →ₗᵢ[ℂ] F,
      L^2 / (2*C) * h ≤ 2 * ‖leak J (Y s)‖ * ‖leak J (v s)‖ +
        2 * ‖view A h X₀ s - compress J (Y s)‖ * ‖velocity A h X₀ s‖ +
        2 * ‖compress J (Y s)‖ * ‖velocity A h X₀ s - compress J (v s)‖ := by
  obtain ⟨s,hs,hb⟩ := travel_witness A hh hx hC hc hL
    (abs_pos.mpr (sub_ne_zero.mpr hrt.ne')) hm
  rw [uIcc_of_le hrt.le] at hs
  refine ⟨s,hs,?_⟩
  intro F _ _ _ G g Y v hf hd hv hY hV J
  exact hb.trans ((Fits.closedNoise (G:=G) (g:=g) hrt hf hd hv hs hY hV J).2.error _ _)

#print axioms Fits.closedNoise
#print axioms NoiseBounds.cost
#print axioms travel_noise
end ADM.Slice
