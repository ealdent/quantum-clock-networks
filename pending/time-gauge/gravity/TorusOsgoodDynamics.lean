import TorusOsgoodLaw
import TorusOsgoodDerivative

/-! # Expectation estimates from a pointwise transport control -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nonnegative energy and a signed classical transport symbol. -/
structure Test (D C : ℝ) (P : Law Ω) (F B : Ω → ℝ) : Prop where
  f : P.Admissible F
  g : P.Admissible B
  nonneg : ∀ z, 0 ≤ F z
  pointwise : ∀ z, |B z| ≤ C * phi D (F z)

theorem phi_max (hD : 0 < D) (hx : 0 ≤ x) : phi D x ≤ D/exp 1 := by
  have e := tangent hD hx (show 0 < D/exp 1 by positivity)
  rwa [div_div_cancel₀ hD.ne',Real.log_exp,sub_self,zero_mul,zero_add] at e

theorem test_of_bounded {F B : Ω → ℝ} (P : Law Ω) (hD : 0 < D) (hc : 0 ≤ C)
    (hf : Measurable F) (hg : Measurable B) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ x) (h : ∀ z, |B z| ≤ C * phi D (F z)) :
    Test D C P F B :=
  ⟨P.bounded hf (fun z => (abs_of_nonneg (hn z)).le.trans (hb z)),
    P.bounded hg (fun z => (h z).trans (mul_le_mul_of_nonneg_left
      (phi_max hD (hn z)) hc)),hn,h⟩

def meanTime (P : ℝ → Law Ω) (F : ℝ → Ω → ℝ) (s : ℝ) := (P s).mean (F s)

variable {P : ℝ → Law Ω} {F G : ℝ → Ω → ℝ} {t r : ℝ}

theorem transport_mean (hD : 0 < D) (hc : 0 ≤ C)
    (h : ∀ s, |s| ≤ T → Test D C (P s) (F s) (G s)) :
    Transport D C T (meanTime P F) (meanTime P G) := by
  intro s hs
  obtain ⟨hf,hg,hn,hp⟩ := h s hs
  exact ⟨(P s).positive hn,(P s).jensen hD hc hf hg hn hp⟩

theorem mean_bound (hD : 0 < D) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∀ s, |s| ≤ T → Test D C (P s) (F s) (G s))
    (hb : Balance T r (meanTime P F) (meanTime P G))
    (he : bound D C T ((P 0).mean (F 0)+r) < D / exp 1) (ht : |t| ≤ T) :
    (P t).mean (F t) ≤ bound D C T ((P 0).mean (F 0)+r) :=
  uniform hD hc hr hb (transport_mean hD hc h) he ht

variable {ι : Type*} {L : Filter ι} {μ : ι → ℝ → Law Ω}
  {f g : ι → ℝ → Ω → ℝ}

/-- Propagation from positive initial data, independent of the construction
of the classical symbol and of the representation of the dynamics. -/
theorem propagate_mean (hD : 0 < D) (hc : 0 ≤ C)
    (h : ∀ᶠ j in L, ∀ t, |t| ≤ T → Test D C (μ j t) (f j t) (g j t))
    (hi : Tendsto (fun j => (μ j 0).mean (f j 0)) L (𝓝 0))
    (hb : VanishingBalance L T (fun j => meanTime (μ j) (f j)) (fun j => meanTime (μ j) (g j))) :
    UniformZero L T (fun j => meanTime (μ j) (f j)) :=
  propagate hD hc hi hb (h.mono fun _ hr => transport_mean hD hc hr)

#print axioms phi_max
#print axioms transport_mean
#print axioms mean_bound
#print axioms propagate_mean
end ADM.Quantum.Osgood
