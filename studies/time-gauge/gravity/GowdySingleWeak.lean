import GowdySingleEscape

/-! # Weak escape is necessary for consistency on any infinite set -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation

/-- One input vector and one physical instrument per resource index. -/
structure Resolves {ι : Type*} (L : Filter ι) (K : Set Point) (x : ι → fixed)
    (T : ι → Reader) : Prop where
  normalized : ∀ᶠ n in L, ‖x n‖ = 1
  reliable : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in L, ∀ z ∈ K, (T n).failure (x n) z δ < ε

theorem UniformRate.resolves {K : Set Point} {x : ℝ → fixed} {T : ℝ → Reader}
    (h : UniformRate K x T) (hx : ∀ r : ℝ, 1 ≤ r → ‖x r‖ = 1) :
    Resolves atTop K x T := by
  refine ⟨(eventually_ge_atTop (1:ℝ)).mono hx,fun δ hd ε he => ?_⟩
  obtain ⟨C,hC,hb⟩ := h δ hd
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop ((C/ε)^2)] with r hr hr'
  intro z hz
  refine (hb r hr z hz).trans_lt ?_
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hr)),mul_comm,←div_lt_iff₀ he]
  exact (Real.lt_sqrt (by positivity)).mpr hr'

theorem FiniteShot.resolves {K : Set Point} (h : FiniteShot K) :
    ∃ (S : Finset ℕ) (T : ℝ → Reader), Resolves atTop K (finiteInput S) T := by
  obtain ⟨S,T,h⟩ := h
  exact ⟨S,T,h.resolves (fun _ hr => finiteInput_unit S hr)⟩

namespace Resolves
variable {ι : Type*} {L : Filter ι} [L.NeBot] {K : Set Point} {x : ι → fixed} {T : ι → Reader}
  (h : Resolves L K x T)
include h

theorem readable : Readable K := by
  intro δ hd ε he
  obtain ⟨n,hn,hb⟩ := (h.normalized.and (h.reliable δ hd ε he)).exists
  exact ⟨Detector.ofInstrument _ hn (T n).device (T n).table,hb⟩

theorem weak_unit (hi : K.Infinite) {v : fixed} (hv : ‖v‖ = 1) :
    Tendsto (fun n => ⟪x n,v⟫_ℂ) L (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,tendsto_order]
  refine ⟨fun _ hb => Eventually.of_forall (fun _ => hb.trans_le (norm_nonneg _)),fun b hb => ?_⟩
  have ha : 0 < b^2/11 := by positivity
  obtain ⟨δ,hd,e⟩ := escape_bound (readable_compact h.readable) hi hv ha
  filter_upwards [h.normalized,h.reliable δ hd _ ha] with n hn hn'
  have he := e _ hn _ hn'
  nlinarith only [he,hb,sq_pos_of_pos hb,norm_nonneg (⟪x n,v⟫_ℂ)]

/-- Reliable estimation forces weak convergence of the launch vectors
to zero. The theorem does not prescribe the occupied modes or readout. -/
theorem weak (hi : K.Infinite) (v : fixed) :
    Tendsto (fun n => ⟪x n,v⟫_ℂ) L (𝓝 0) := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : (‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hu : ‖(‖v‖:ℂ)⁻¹ • v‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hs := (h.weak_unit hi hu).const_mul (‖v‖:ℂ)
  simpa only [inner_smul_right,←mul_assoc,mul_inv_cancel₀ hn,one_mul,mul_zero] using hs

/-- Every fixed finite list of physical occupations loses all its mass. -/
theorem finite_mass (hi : K.Infinite) (F : Finset Balanced) :
    Tendsto (fun n => ∑ w ∈ F, ‖⟪fixedBasis w,x n⟫_ℂ‖^2) L (𝓝 0) := by
  have hs (w : Balanced) :
      Tendsto (fun n => ‖⟪fixedBasis w,x n⟫_ℂ‖^2) L (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),norm_inner_symm (x := x _)]
      using (h.weak hi (fixedBasis w)).norm.pow 2
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum (f:=fun w n => ‖⟪fixedBasis w,x n⟫_ℂ‖^2)
      (a:=fun _ => (0:ℝ)) F (fun w _ => hs w)

end Resolves

#print axioms FiniteShot.resolves
#print axioms Resolves.weak
#print axioms Resolves.finite_mass

end ADM.Gowdy.Single
