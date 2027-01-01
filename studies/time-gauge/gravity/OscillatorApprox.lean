import OscillatorApproxAbsolute

/-! # From admissible finite tensor sections to conditional clock dynamics -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open Readout

variable {m c : ℝ} {Ψ : R → Space} {σ₀ σ : R}

/-- One directed family using the original test core. The index consists
only of a finite list of smooth labels and a requested precision level. -/
theorem net_iff (hc : c ≠ 0) : Solution m c Ψ ↔
    ∃ A : Index → R → P, (∀ i, Section (A i)) ∧ ∀ (W : Submodule ℝ R)
      [FiniteDimensional ℝ W], Converges refinement A m c Ψ W := by
  constructor
  · intro u
    exact ⟨Hilbert.family u,Hilbert.section_mem u,fun W _ => Hilbert.net u W⟩
  rintro ⟨A,ha,b⟩
  apply (closure_iff hc).mpr
  intro W _ K M ε he
  obtain ⟨i,h⟩ := (b W K M ε he).exists
  exact ⟨A i,ha i,h⟩

/-- A packet approximant is itself a nonzero vector throughout the
patch once it is sufficiently accurate. Its probability errors are
uniform in both variables of the readout, without a smearing cutoff. -/
theorem packet_patch (m : ℝ) (hc : c ≠ 0) (σ₀ : R)
    {ι : Type} [Fintype ι] (b : R) (d : ι → R)
    {S : Set (ι → ℝ)} (hs : IsCompact S) (hp : ∀ t ∈ S, Profile.Positive (affine b d t))
    (r : R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in refinement, ∀ t ∈ S,
      let A := approximant m hc σ₀ (1 + field σ₀) i
      let τ := affine b d t
      Error m c σ₀ (1 + field σ₀) A τ r ε ∧ embed (A τ) ≠ 0 ∧
        ∀ f z, |probability (probe z f) (embed (A τ)) - readings m c σ₀ τ f z| < ε := by
  let δ := min 1 (ε/4)
  have dp : 0 < δ := by unfold δ; positivity
  have de : δ ≤ ε/4 := min_le_right _ _
  filter_upwards [affine_patch m hc σ₀ (1 + field σ₀) b d hs hp r δ dp] with i hi t ht
  have e := hi t ht
  refine ⟨e.mono (by linarith),?_,fun f z => ?_⟩
  · intro h
    have k := e.value
    rw [h,zero_sub,norm_neg,←packet_state] at k
    exact (not_lt_of_ge (packet_lower _ _ _ _)) (k.trans_le (min_le_left _ _))
  · apply (packet_bound _ _ _ _ _ f z).trans_lt
    linarith [e.value]

/-- The packet distinguishes finite-direction closure from closure with
a uniform residual bound over all smooth unit directions. -/
theorem packet_separation (hm : m ≠ 0) (hc : c ≠ 0)
    (h₀ : Profile.Positive σ₀) (hs : Profile.Positive σ) :
    GraphClosure m c (packet m c σ₀) ∧ ¬AbsoluteAt m c σ (packet m c σ₀ σ) := by
  refine ⟨in_closure (packet_solution m hc σ₀),fun h => ?_⟩
  obtain ⟨δ,d,g⟩ := no_unit_ball hm c h₀ hs
  obtain ⟨F,hf,e,b⟩ := h.relative hs δ d
  obtain ⟨L,hL,k⟩ := g F hf e
  exact (not_lt_of_ge k.le) (b L hL)

#print axioms net_iff
#print axioms packet_patch
#print axioms packet_separation
end ADM.Quantum.HalfFock.Oscillator.Approx
