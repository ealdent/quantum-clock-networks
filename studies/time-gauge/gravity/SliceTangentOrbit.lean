import SliceTangentContact

/-! # A moving semibounded orbit misses a geometric tangent -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {V₀ Y : Op E} {t r e : ℝ} {x : X}

theorem Orbit.noncentral (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hm : ¬ Attains U r e) (hd : HasDerivAt Z V₀ t) {a b : ℝ} (hn : Z a ≠ Z b) :
    ¬ Commute (Z t) V₀ := by
  intro hc
  have hw := (strongRate_of_deriv hd).weak
  exact hm (hu.attains_translate (ho.unrestricted (hu.at_generator t) hw hc
    (fun hv => hn (ho.fixed_of_zero hu (hv ▸ hw) a b)) e) r)

/-- The coefficient precedes the quantifier on the candidate fields. The
linear lower bound holds at one fixed location on a punctured neighborhood. -/
theorem Orbit.tangent_loss (hu : GroupLaw U) (ho : Orbit U Y Z)
    (hm : ¬ Attains U r e) {a b : ℝ} (hn : Z a ≠ Z b)
    {F : ℝ → X → Op E} (hf : ContinuousAt (F t) x)
    (he : ∀ᶠ s in 𝓝 t, F s x = Z s) (hd : DifferentiableAt ℝ (fun s => F s x) t) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : ℝ → X → Op E, W t = F t →
      Dense {y : X | ∀ᶠ s in 𝓝 t, Commute (W t y) (W s x)} →
        ∀ᶠ s in 𝓝[≠] t, c * |s-t| < ‖F s x - W s x‖ := by
  have hz := hd.hasDerivAt.congr_of_eventuallyEq (show Z =ᶠ[𝓝 t] (fun s => F s x) from
    he.mono fun _ h => h.symm)
  obtain ⟨c,hc,hl⟩ := tangent_contact hf he.self_of_nhds hz (ho.noncentral hu hm hz hn)
  refine ⟨c,hc,fun W hw hW => ?_⟩
  rw [hw] at hW
  have h := hl (fun s => W s x) ((congrFun hw x).trans he.self_of_nhds) hW
  filter_upwards [h,he.filter_mono nhdsWithin_le_nhds] with s hs hs'
  rwa [hs']

#print axioms Orbit.noncentral
#print axioms Orbit.tangent_loss

end ADM.Slice
