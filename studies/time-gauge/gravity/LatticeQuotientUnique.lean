import LatticeQuotientLocal

/-! Uniqueness modulo translations, across all stabilizer strata. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

variable {γ η : ℝ → Input S} {p : ℝ} {U : Set ℝ}

private theorem eventually_segment {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 p, P r) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ uIcc p q, P t := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,?_⟩
  intro q hq t ht
  apply hb
  rw [Real.dist_eq,abs_lt] at hq ⊢
  rcases mem_uIcc.mp ht with h|h <;> constructor <;> linarith [h.1,h.2]

variable (u : Chart S s c)

/-- If two characteristic curves meet up to translation, then the same
is true at the other end of any sufficiently short common segment.
No invariance of the open chart box under translations is required. -/
theorem Chart.orbit_segment (hγ : UnitCharacteristic u γ p) (hη : UnitCharacteristic u η p)
    (he : SameOrbit (γ p) (η p)) :
    ∀ᶠ q in 𝓝 p, (∀ t ∈ uIcc p q, UnitCharacteristic u γ t) →
      (∀ t ∈ uIcc p q, UnitCharacteristic u η t) → SameOrbit (γ q) (η q) := by
  have hF : ContDiffAt ℝ 1 (canonicalField (-4/c) u.H) (γ p) :=
    (canonicalField_smooth _ (u.smooth_at hγ.inside)).of_le (by simp)
  obtain ⟨K,A,hA,hL⟩ := hF.exists_lipschitzOnWith
  let W := A ∩ {x | Inside s u.t x}
  have hW : W ∈ 𝓝 (γ p) := inter_mem hA hγ.inside.nhds
  have h₁ : ∀ᶠ t in 𝓝 p, γ t ∈ W := hγ.continuousAt.preimage_mem_nhds hW
  have h₂ := nearest_eventually hγ.continuousAt hη.continuousAt he hW
  filter_upwards [eventually_segment h₁,eventually_segment h₂] with q hx hy hγ' hη'
  obtain ⟨a,_,h⟩ := orbit_comparison (W:=W) (hL.mono inter_subset_left)
    (fun _ hi => hi.2) hγ' hη' hx hy
  obtain ⟨b,hb⟩ := he
  have hm := h b
  rw [(squareGap_zero ..).mpr hb] at hm
  refine ⟨a,(squareGap_zero ..).mp ?_⟩
  apply le_antisymm _ (squareGap_nonneg ..)
  exact nonpos_of_mul_nonpos_right hm (Real.exp_pos _)

/-- Germ form for applications without a specified common interval. -/
theorem Chart.orbit_germ (hγ : ∀ᶠ t in 𝓝 p, UnitCharacteristic u γ t)
    (hη : ∀ᶠ t in 𝓝 p, UnitCharacteristic u η t) (he : SameOrbit (γ p) (η p)) :
    ∀ᶠ t in 𝓝 p, SameOrbit (γ t) (η t) := by
  filter_upwards [u.orbit_segment hγ.self_of_nhds hη.self_of_nhds he,
    eventually_segment hγ,eventually_segment hη] with t h ht hs
  exact h ht hs

/-- Full interval uniqueness up to instantaneous translations. This
includes singular points of the moment level. The only velocity
hypotheses are ordinary differentiability, unit clock speed and the
intrinsic characteristic condition on the actual reduced ADM form. -/
theorem Chart.orbit_unique (hc : IsPreconnected U)
    (hγ : ∀ t ∈ U, UnitCharacteristic u γ t)
    (hη : ∀ t ∈ U, UnitCharacteristic u η t)
    (hp : p ∈ U) (he : SameOrbit (γ p) (η p)) :
    ∀ q ∈ U, SameOrbit (γ q) (η q) := by
  let P := fun r => SameOrbit (γ r) (η r)
  have hloc (t : ℝ) (ht : t ∈ U) : ∀ᶠ q in 𝓝[U] t, P t ↔ P q := by
    by_cases h : P t
    · apply eventually_nhdsWithin_iff.mpr
      filter_upwards [u.orbit_segment (hγ t ht) (hη t ht) h] with q hs hq
      have hi := hc.ordConnected.uIcc_subset ht hq
      exact iff_of_true h (hs (fun r hr => hγ r (hi hr)) (fun r hr => hη r (hi hr)))
    · apply Eventually.filter_mono nhdsWithin_le_nhds
      exact (eventually_separate (hγ t ht).continuousAt (hη t ht).continuousAt h).mono
        fun _ hq => iff_of_false h hq
  intro q hq
  exact (hc.induction₂ (fun x y => P x ↔ P y) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hp hq).mp he

#print axioms Chart.orbit_segment
#print axioms Chart.orbit_germ
#print axioms Chart.orbit_unique
end ADM.Quantum.LatticeChart
