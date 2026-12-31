import SliceWeylExchangeDetection
import SliceWeylPulseStrong

/-! # Small-pulse limits with the exact central sign -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {a b : Mode → ℂ} {d : ℂ}
  (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
  (hb : Summable (fun k => ‖b k‖^2)) (g0 : ∀ i, b (0,i) = 0)


variable {ι : Type*} {l : Filter ι} {r t : ι → ℝ}

/-- The commutator divided by the product of the two pulse sizes
converges strongly on every state. -/
theorem exchange_strong_slope (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core))
    (hr : Tendsto r l (𝓝[≠] 0)) (ht : Tendsto t l (𝓝[≠] 0)) (x : Space) :
    Tendsto (fun i => (r i * t i)⁻¹ •
      ((U a ha h0 (r i) * U b hb g0 (t i) - U b hb g0 (t i) * U a ha h0 (r i)) x))
        l (𝓝 ((-d) • x)) := by
  refine Exchange.strong_slope (exchange ha h0 hb g0 hc) (U_norm hb g0) hr ht x ?_ ?_
  · simpa only [Function.comp_apply,U_zero,ContinuousLinearMap.one_apply]
      using ((U_continuous ha h0 x).tendsto 0).comp (hr.mono_right nhdsWithin_le_nhds)
  · simpa only [Function.comp_apply,U_zero,ContinuousLinearMap.one_apply]
      using ((U_continuous hb g0 x).tendsto 0).comp (ht.mono_right nhdsWithin_le_nhds)

/-- The operator norm determines the modulus of the core coefficient. -/
theorem exchange_norm_slope (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core))
    (hr : Tendsto r l (𝓝[≠] 0)) (ht : Tendsto t l (𝓝[≠] 0)) :
    Tendsto (fun i => ‖U a ha h0 (r i) * U b hb g0 (t i) -
      U b hb g0 (t i) * U a ha h0 (r i)‖ / |r i * t i|) l (𝓝 ‖d‖) :=
  Exchange.norm_slope (exchange ha h0 hb g0 hc) (U_norm ha h0) (U_norm hb g0) hr ht

/-- The closed four-pulse loop even converges after rescaling in operator
norm. Only the product of the amplitudes needs to go to zero. -/
theorem exchange_loop_slope (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core))
    (hp : Tendsto (fun i => r i * t i) l (𝓝[≠] 0)) :
    Tendsto (fun i => (r i * t i)⁻¹ •
      (U a ha h0 (r i) * U b hb g0 (t i) * U a ha h0 (-r i) * U b hb g0 (-t i) - 1))
        l (𝓝 ((-d) • (1 : Space →L[ℂ] Space))) := by
  refine (((Exchange.phase_slope d).comp hp).smul
    (tendsto_const_nhds (x := (1 : Space →L[ℂ] Space)))).congr'
      (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul,← neg_mul,exchange_loop ha h0 hb g0 hc,
    smul_assoc]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,sub_smul,one_smul]

#print axioms exchange_strong_slope
#print axioms exchange_norm_slope
#print axioms exchange_loop_slope
end ADM.Slice.Tidal.Fock.Pulse
