import SplitRecoveryPulseFTC
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong limits of weak Schrödinger orbits -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ}

variable {a b : ℝ} {L : ℝ → H}

/-- Bounded convergence only requires almost-everywhere convergence in time. -/
theorem integral_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → ℝ → X} {g : ℝ → X} (hf : ∀ j, Continuous (F j)) (hc : ∀ j t, ‖F j t‖ ≤ C)
    (hl : ∀ᵐ t : ℝ, t ∈ Ioo a b → Tendsto (fun j => F j t) atTop (𝓝 (g t)))
    {c d : ℝ} (hc' : c ∈ Ioo a b) (hd : d ∈ Ioo a b) (hcd : c ≤ d) :
    Tendsto (fun j => ∫ t in c..d, F j t) atTop (𝓝 (∫ t in c..d, g t)) := by
  simp only [intervalIntegral.integral_of_le hcd]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun j => (hf j).aestronglyMeasurable) (integrable_const _)
    (fun j => Eventually.of_forall fun t => hc j t) ?_
  filter_upwards [ae_restrict_of_ae hl,ae_restrict_mem measurableSet_Ioc] with t ht htd
  exact ht ⟨hc'.1.trans htd.1,htd.2.trans_lt hd.2⟩

variable [CompleteSpace H]
theorem Pulse.vanishes (hp : Pulse J A z ψ) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hc : ∀ j t, ‖ψ j t‖ ≤ C)
    (hl : ∀ᵐ t : ℝ, t ∈ Ioo a b → Tendsto (fun j => ψ j t) atTop (𝓝 (L t)))
    (hL : ContinuousOn L (Ioo a b)) (t : ℝ) (ht : t ∈ Ioo a b) : L t = 0 := by
  have hz {c d : ℝ} (hc' : c ∈ Ioo a b) (hd : d ∈ Ioo a b) (hcd : c ≤ d) :
      (∫ r in c..d, L r) = 0 :=
    hp.integral_collapse hJ ha h hs hc (fun _ => c) (fun _ => d)
      (integral_limit hp.continuous hc hl hc' hd hcd)
  have he : (fun x => ∫ r in t..x, L r) =ᶠ[𝓝 t] (fun _ => (0:H)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rcases le_total t x with htx | hxt
    · exact hz ht hx htx
    rw [intervalIntegral.integral_symm,hz hx ht hxt,neg_zero]
  have hd := intervalIntegral.integral_hasDerivAt_right (a:=t) IntervalIntegrable.refl
    (hL.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hL.continuousAt (isOpen_Ioo.mem_nhds ht))
  exact hd.unique ((hasDerivAt_const t (0:H)).congr_of_eventuallyEq he)

theorem Pulse.no_orbit (hp : Pulse J A z ψ) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hc : ∀ j t, ‖ψ j t‖ ≤ C)
    (hn : ∃ t ∈ Ioo a b, L t ≠ 0) (hL : ContinuousOn L (Ioo a b)) :
    ¬ (∀ t ∈ Ioo a b, Tendsto (fun j => ψ j t) atTop (𝓝 (L t))) := by
  intro hl
  obtain ⟨t,ht,hne⟩ := hn
  exact hne (hp.vanishes hJ ha h hs hc (Eventually.of_forall hl) hL t ht)

#print axioms integral_limit
#print axioms Pulse.vanishes
#print axioms Pulse.no_orbit
end ADM.SplitWick.Recovery
