import SliceEndpointMean

/-! # Order and equality detected on the compact support -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]


variable (m : Mean Ω) {f g : C(Ω,ℝ)}

theorem Mean.envelope (hs : ∀ ξ ∈ m.support, f ξ < 0) (ξ : Ω) :
    ∃ u : C(Ω,ℝ), (∀ η, 0 ≤ u η) ∧ m.avg u = 0 ∧ f ξ < u ξ := by
  by_cases h : ξ ∈ m.support
  · exact ⟨0,fun _ => le_rfl,map_zero _,hs ξ h⟩
  simp only [Mean.support,Set.mem_setOf_eq] at h
  push Not at h
  obtain ⟨u,hn,he,hu⟩ := h
  let a := (|f ξ|+1) / u ξ
  have ha : 0 < a := div_pos (by positivity) (lt_of_le_of_ne (hn ξ) (Ne.symm hu))
  refine ⟨a • u,fun η => mul_nonneg ha.le (hn η),by rw [map_smul,he,smul_zero],?_⟩
  change f ξ < (|f ξ|+1) / u ξ * u ξ
  rw [div_mul_cancel₀ _ hu]
  linarith [le_abs_self (f ξ)]

theorem Mean.strict_nonpos (hs : ∀ ξ ∈ m.support, f ξ < 0) : m.avg f ≤ 0 := by
  classical
  choose u hn he hu using m.envelope hs
  let U (ξ : Ω) := {η | f η < u ξ η}
  have ho : ∀ ξ, IsOpen (U ξ) := fun ξ => isOpen_lt f.continuous (u ξ).continuous
  obtain ⟨s,hs'⟩ := (isCompact_univ (X:=Ω)).elim_finite_subcover U ho
    (fun ξ _ => Set.mem_iUnion.mpr ⟨ξ,hu ξ⟩)
  calc
    _ ≤ m.avg (∑ ξ ∈ s, u ξ) := by
      apply m.mono
      intro η
      obtain ⟨ξ,hξ,hη⟩ := Set.mem_iUnion₂.mp (hs' (mem_univ η))
      rw [ContinuousMap.sum_apply]
      exact (le_of_lt (show f η < u ξ η from hη)).trans
        (Finset.single_le_sum (f:=fun i => u i η) (fun i _ => hn i η) hξ)
    _ = 0 := by simp [map_sum,he]

theorem Mean.mono_support (hs : ∀ ξ ∈ m.support, f ξ ≤ g ξ) : m.avg f ≤ m.avg g := by
  by_contra! h
  let a := (m.avg f - m.avg g)/2
  have hn : 0 < a := by dsimp [a]; linarith
  have hb := m.strict_nonpos (f:=f-g-ContinuousMap.const Ω a)
    (fun ξ hξ => sub_neg.mpr ((sub_nonpos.mpr (hs ξ hξ)).trans_lt hn))
  rw [map_sub,map_sub,m.const] at hb
  dsimp [a] at hb
  linarith
theorem Mean.congr (hs : ∀ ξ ∈ m.support, f ξ = g ξ) : m.avg f = m.avg g :=
  le_antisymm (m.mono_support fun ξ hξ => (hs ξ hξ).le)
    (m.mono_support fun ξ hξ => (hs ξ hξ).ge)

theorem Mean.nonempty : m.support.Nonempty := by
  by_contra h
  have he : m.avg 1 = m.avg 0 :=
    m.congr (fun ξ hξ => False.elim (h ⟨ξ,hξ⟩))
  rw [m.one,map_zero] at he
  exact one_ne_zero he

theorem Mean.strict (hf : ∀ ξ, 0 ≤ f ξ) {ξ : Ω} (hξ : ξ ∈ m.support)
    (hp : 0 < f ξ) : 0 < m.avg f :=
  lt_of_le_of_ne (m.pos f hf) fun e => hp.ne (m.on_support hf e.symm hξ).symm

theorem Mean.maximizer (f : C(Ω,ℝ)) :
    ∃ ξ ∈ m.support, ∀ η ∈ m.support, f η ≤ f ξ :=
  m.compact.exists_isMaxOn m.nonempty f.continuous.continuousOn

#print axioms Mean.envelope
#print axioms Mean.strict_nonpos
#print axioms Mean.mono_support
#print axioms Mean.congr
#print axioms Mean.nonempty
#print axioms Mean.strict
#print axioms Mean.maximizer

end Endpoint

end ADM.Slice
