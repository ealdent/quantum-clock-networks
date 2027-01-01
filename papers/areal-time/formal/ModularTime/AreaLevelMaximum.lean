import ModularTime.AreaLevelLift

/-! A compact family with angular coverage has a range of slopes of width
at least eight pi at the maximizing profiles. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Level
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    {u z : P → ℝ}

def AtTopValue (u : P → ℝ) (p : P) : Prop := ∀ q, u q ≤ u p

theorem high_far (h : Covers u z) (hc : Continuous u) (hz : Continuous z)
    (m d : ℝ) (hd : 0 ≤ d) (hu : d < 4*π) :
    ∃ p, AtTopValue u p ∧ d ≤ |z p-m| := by
  let s := {p | d ≤ |z p-m|}
  have hs : IsCompact s :=
    (isClosed_le continuous_const (hz.sub continuous_const).abs).isCompact
  have hn : s.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨q,_,hq⟩ := h (u p-1) ⟨p,by linarith⟩ m d hd hu
    exact ⟨q,hq.le⟩
  obtain ⟨p,hp,hm⟩ := hs.exists_isMaxOn hn hc.continuousOn
  refine ⟨p,?_,hp⟩
  intro q
  by_contra! ht
  obtain ⟨r,hr,hf⟩ := h (u p) ⟨q,ht⟩ m d hd hu
  exact hr.not_ge (hm (show r ∈ s from hf.le))

theorem width (h : Covers u z) (hc : Continuous u) (hz : Continuous z) :
    ∃ a b, AtTopValue u a ∧ AtTopValue u b ∧ 8*π ≤ z b-z a := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  let s := {q | u p ≤ u q}
  have hs : IsCompact s := (isClosed_le continuous_const hc).isCompact
  have hn : s.Nonempty := ⟨p,show u p ≤ u p from le_rfl⟩
  have hmax (q) (hq : q ∈ s) : AtTopValue u q :=
    fun r => le_trans (hp (mem_univ r)) hq
  obtain ⟨a,ha,h₁⟩ := hs.exists_isMinOn hn hz.continuousOn
  obtain ⟨b,hb,h₂⟩ := hs.exists_isMaxOn hn hz.continuousOn
  refine ⟨a,b,hmax a ha,hmax b hb,?_⟩
  by_contra! ht
  have hl : z a ≤ z b := h₁ hb
  obtain ⟨q,hq,hf⟩ := high_far h hc hz ((z a+z b)/2) ((z b-z a)/4+2*π)
    (by linarith [pi_pos]) (by linarith)
  have hq' : q ∈ s := hq p
  have hh : z a ≤ z q := h₁ hq'
  have hh' : z q ≤ z b := h₂ hq'
  rcases le_abs.mp hf with h|h <;> linarith

end ModularTime.Gowdy.HistoryReader.Level
